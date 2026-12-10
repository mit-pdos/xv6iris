import importlib.util
import unittest
from pathlib import Path

PATH = Path(__file__).resolve().parents[1] / "lean_lint.py"
SPEC = importlib.util.spec_from_file_location("lean_lint", PATH)
lint = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(lint)


def lints(src):
    return [(l, line) for l, _p, line, _m in lint.lint_text("Xv6/X.lean", src)]


class BlankingTests(unittest.TestCase):
    def test_offsets_are_preserved(self):
        src = 'a -- c\n/- x\n y -/ b "s\\"t" c\n'
        out = lint.blank_comments_and_strings(src)
        self.assertEqual(len(out), len(src))
        self.assertEqual(out.count("\n"), src.count("\n"))
        self.assertEqual(out.split(), ["a", "b", "c"])

    def test_nested_block_comments(self):
        out = lint.blank_comments_and_strings("/- a /- b -/ sorry -/ keep")
        self.assertEqual(out.split(), ["keep"])


class TokenLintTests(unittest.TestCase):
    def test_sorry_in_code_is_found_with_its_line(self):
        self.assertEqual(lints("theorem t : True := by\n  sorry\n"), [("sorry", 2)])

    def test_sorry_in_comments_and_strings_is_not(self):
        src = ('/-- `kwait_proof` is `sorry`-free. -/\n'
               '-- no sorry here\n'
               'def s := "sorry"\n'
               'theorem t : True := trivial\n')
        self.assertEqual(lints(src), [])

    def test_identifiers_containing_the_word_are_not_tokens(self):
        self.assertEqual(lints("def sorry_free := 1\ndef x := no_sorry'\ndef admitted := 2\n"), [])

    def test_admit_native_decide_axiom_autoimplicit(self):
        src = ("theorem a : P := by admit\n"
               "theorem b : P := by native_decide\n"
               "axiom c : P\n"
               "private axiom d : P\n"
               "set_option autoImplicit true\n"
               "def axiomatic := 1  -- axiom in a name or a comment is fine\n")
        self.assertEqual(lints(src), [("sorry", 1), ("native", 2), ("axiom", 3), ("axiom", 4),
                                      ("options", 5)])

    def test_trust_bypasses(self):
        src = ("theorem a : P := by decide +native\n"
               "@[implemented_by g] def f := 1\n"
               "attribute [csimp] h\n"
               "set_option debug.skipKernelTC true in\n"
               "@[extern \"c_f\"] opaque k : Nat\n"
               "theorem b : P := by decide (config := {native := true})\n"
               "def externalName := 1  -- implemented_by in a comment is fine\n")
        self.assertEqual(sorted(lints(src)), [("trust", 1), ("trust", 2), ("trust", 3), ("trust", 4),
                                              ("trust", 5), ("trust", 6)])

    def test_quoted_identifiers_are_skipped(self):
        self.assertEqual(lints("def «sorry» : Nat := 0\n"), [])


class SideTreeTests(unittest.TestCase):
    def test_vtest_gets_sorry_but_not_native_or_drift(self):
        import os, tempfile
        with tempfile.TemporaryDirectory() as d:
            for rel, text in {
                    "Xv6.lean": "import Xv6.A\n", "MachCSL.lean": "", "Weak.lean": "", "Xv6/A.lean": "",
                    "vtest-lean/Vtest/Ok.lean": "theorem t : P := by native_decide\n",
                    "vtest-lean/Vtest/Bad.lean": "theorem t : P := by sorry\n"}.items():
                os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
                with open(os.path.join(d, rel), "w", encoding="utf-8") as f:
                    f.write(text)
            found, n = lint.run(d)
        self.assertEqual([(l, p) for l, p, _, _ in found], [("sorry", "vtest-lean/Vtest/Bad.lean")])
        self.assertEqual(n, 3)


class ImportTests(unittest.TestCase):
    def test_header_imports_only(self):
        src = ("/-\nimport Xv6.InAComment\n-/\n"
               "import Xv6.A\n"
               "import MachCSL.B -- trailing\n"
               "\n"
               "namespace Xv6\n"
               "-- import Xv6.NotAnImport\n"
               "import Xv6.AfterTheHeader\n")
        self.assertEqual(lint.imports_of(src), ["Xv6.A", "MachCSL.B"])


class DriftTests(unittest.TestCase):
    def srcs(self, **extra):
        s = {"Xv6.lean": "import Xv6.A\n", "MachCSL.lean": "import MachCSL.M\n", "Weak.lean": "",
             "Xv6/A.lean": "import Xv6.B\nimport MachCSL.M\n", "Xv6/B.lean": "",
             "MachCSL/M.lean": ""}
        s.update(extra)
        return s

    def drift(self, sources, allow=()):
        return [(p, m) for l, p, _line, m in lint.lint_drift("/nonexistent", sources, list(allow))]

    def test_a_reached_tree_is_clean(self):
        self.assertEqual(self.drift(self.srcs()), [])

    def test_an_unimported_file_is_drift(self):
        got = self.drift(self.srcs(**{"Xv6/Orphan.lean": "import Xv6.B\n"}))
        self.assertEqual(len(got), 1)
        self.assertEqual(got[0][0], "Xv6/Orphan.lean")
        self.assertIn("no build compiles it", got[0][1])

    def test_a_file_reached_only_from_an_orphan_is_drift_too(self):
        got = self.drift(self.srcs(**{"Xv6/Orphan.lean": "import Xv6.Leaf\n", "Xv6/Leaf.lean": ""}))
        self.assertEqual(sorted(p for p, _ in got), ["Xv6/Leaf.lean", "Xv6/Orphan.lean"])

    def test_an_allow_row_declares_a_deliberate_omission(self):
        s = self.srcs(**{"Xv6/Orphan.lean": ""})
        self.assertEqual(self.drift(s, ["Xv6/Orphan.lean"]), [])

    def test_stale_and_lying_allow_rows_are_errors(self):
        got = self.drift(self.srcs(), ["Xv6/Gone.lean"])
        self.assertIn("no such file exists", got[0][1])
        got = self.drift(self.srcs(), ["Xv6/B.lean"])
        self.assertIn("a lie about the build", got[0][1])

    def test_missing_and_duplicate_imports(self):
        got = self.drift(self.srcs(**{"Xv6/A.lean": "import Xv6.B\nimport Xv6.B\nimport Xv6.Nope\n"
                                                    "import MachCSL.M\nimport Iris.Whatever\n"}))
        msgs = sorted(m for _, m in got)
        self.assertEqual(msgs, ["imports Xv6.B twice", "imports Xv6.Nope, which has no file"])


class StageLintTests(unittest.TestCase):
    def hits(self, src, path="Weak/Emit/Step.lean", allow=()):
        return [line for _l, _p, line, _m in lint.lint_stage(path, src, set(allow))]

    def test_version_and_stage_tokens_in_declared_names(self):
        for d in ("def pstepV2P := 1", "def v2Roles := 1", "theorem SailS0.wk : True := trivial",
                  "namespace Weak.Prom.SailS0b", "def stepU0 := 1", "def laneD1b := 1", "structure LaneState where",
                  "namespace Weak.Logic.RowH"):
            self.assertEqual(self.hits(d + "\n"), [1], d)

    def test_paths(self):
        self.assertTrue(self.hits("", path="Weak/Litmus/RowF.lean"))
        self.assertTrue(self.hits("", path="Weak/Walk/SailS0Walk.lean"))
        self.assertEqual(self.hits("", path="Weak/Litmus/Coherence.lean"), [])

    def test_legitimate_names_pass(self):
        src = ("def coRW1 := 1\ndef coWR0 := 1\ndef w22F := 1\ndef isa2F := 1\ndef oota42 := 1\ndef lbfd59 := 1\n"
               "def toU64 := 1\ndef mix26a := 1\ntheorem trapLb_allowed : True := trivial\n")
        self.assertEqual(self.hits(src), [])

    def test_allow_list(self):
        self.assertEqual(self.hits("def depsOfC0 := 1\n", allow={"depsOfC0"}), [])
        self.assertEqual(self.hits("def depsOfC0 := 1\n"), [1])

    def test_comments_strings_locals_are_not_names(self):
        src = ('/-- machine v2, stage S0, lane D1b -/\ndef f (v2 s0 : Nat) : Nat := let S0 := 1; v2 + s0 + S0\n'
               '-- pstepV2P\ndef g := "SailS0b"\n')
        self.assertEqual(self.hits(src), [])

    def test_every_row_lane_hits_and_row_kit_passes(self):
        for lane in ("RowA", "RowCo", "RowD", "RowF", "RowH", "RowX"):
            self.assertEqual(self.hits("", path=f"Weak/Prom/SailL{lane}.lean"), [0], lane)
            self.assertEqual(self.hits(f"namespace Weak.Litmus.{lane}\n"), [1], lane)
        self.assertEqual(self.hits("namespace Weak.Logic.RowKit\ndef RowCoh := 1\n", path="Weak/Logic/RowKit.lean"),
                         [])

    def test_constructors_fields_and_syntax_heads(self):
        self.assertEqual(self.hits("inductive Step where\n  | stepV2 : Step\n  | coRW1 (n : Nat) : Step\n"), [2])
        self.assertEqual(self.hits("structure Cfg where\n  mkS0 ::\n  wkV2 : Nat\n  w22F {n : Nat} (h : n = 0) : Nat\n"
                                   "  gV3 : Nat := 0\n"), [2, 3, 5])
        self.assertEqual(self.hits('macro "s0_proof" : tactic => `(tactic| rfl)\n'), [1])
        self.assertEqual(self.hits('local macro "k_tail " h:ident : tactic => `(tactic| rfl)\n'), [])
        self.assertEqual(self.hits('syntax (name := xkWalkV2) "xk_walk" ident : tactic\n'), [1])
        self.assertEqual(self.hits('-- macro "s0_proof" : tactic\n/- syntax "v2_run" : tactic -/\n'), [])

    def test_lone_x_is_not_a_lane(self):
        # `X` is everywhere a register or relation suffix (`wrX`, `poX`, `uxaXget`), so a lone `X` is no lane id;
        # a retired name such as the walker `wkX` is tools/ci/delgrep_weak.py's to forbid, not this lint's
        self.assertEqual(self.hits("structure Cfg where\n  wkX : Nat\ndef wrX := 1\n"), [])

    def test_where_and_let_rec_names(self):
        self.assertEqual(self.hits("def f : Nat := g\nwhere\n  gV2 : Nat := 1\n  go (n : Nat) : Nat := n\n"), [3])
        self.assertEqual(self.hits("def f : Nat :=\n  let rec goS0 : Nat := 1\n  goS0\n"), [2])
        # a structure instance `… where` assigns fields, it declares nothing
        self.assertEqual(self.hits("def p : P where\n  wkV2 := 1\n"), [])

    def test_allow_rows_excuse_one_component(self):
        self.assertEqual(self.hits("def SailS0.depsOfC0 := 1\n", allow={"depsOfC0"}), [1])
        self.assertEqual(self.hits("def Weak.PromiseMach.depsOfC0 := 1\n", allow={"depsOfC0"}), [])

    def test_stage_hits_api(self):
        self.assertEqual(lint.stage_hits("Weak/Prom/SailLRowA"), ["RowA"])
        self.assertEqual(lint.stage_hits("Weak.Prom.SailS0b.XWalk.app"), ["S0b"])
        self.assertEqual(lint.stage_hits("pstepV2P_amoPend_some"), ["V2"])
        self.assertEqual(lint.stage_hits("Weak.Walk.walk_bind"), [])
        self.assertEqual(lint.stage_hits("U8"), [])
        self.assertEqual(lint.stage_hits("U128"), [])
        self.assertEqual(lint.stage_hits("U3a"), ["U3a"])

    def tree(self, d, files):
        import os
        for rel, text in files.items():
            os.makedirs(os.path.dirname(os.path.join(d, rel)) or d, exist_ok=True)
            with open(os.path.join(d, rel), "w", encoding="utf-8") as f:
                f.write(text)

    def test_the_tree_the_allow_file_and_stale_rows(self):
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            self.tree(d, {"Xv6.lean": "import Xv6.V2\n", "MachCSL.lean": "", "Weak.lean": "import Weak.Prom.SailS0Walk\n",
                          "Xv6/V2.lean": "def pstepV2P := 1\n",
                          "Weak/Prom/SailS0Walk.lean": "def depsOfC0 := 1\ndef pmaB0 := 1\n",
                          "tools/ci/stage_allow.txt": "# rows\ndepsOfC0 # quadrant 0\ncoRW1 # not a hit\ngone # no name\n"})
            found, _ = lint.run(d, only=["stage"])
            got = [(p, line, m.split(" -- ")[0]) for _l, p, line, m in found]
            self.assertEqual(got, [
                ("Weak/Prom/SailS0Walk.lean", 0, "path component `SailS0Walk` carries the stage/lane/version token `S0`"),
                ("Weak/Prom/SailS0Walk.lean", 2,
                 "declared name `pmaB0` carries the stage/lane/version token `B0` (a name says what a thing is; "
                 "its history goes to notes/progress/)"),
                ("tools/ci/stage_allow.txt", 0, "the row `coRW1` excuses no stage/lane/version token of a name"),
                ("tools/ci/stage_allow.txt", 0, "the row `gone` excuses no stage/lane/version token of a name")])
            found, _ = lint.run(d, only=["stage"], stage_allow="/dev/null")
            self.assertEqual(sorted(line for _l, _p, line, _m in found), [0, 1, 2])
            found, _ = lint.run(d)          # every lint: only the stage findings, none for Xv6/
            self.assertEqual(sorted((l, p) for l, p, _line, _m in found),
                             [("stage", "Weak/Prom/SailS0Walk.lean")] * 2 + [("stage", "tools/ci/stage_allow.txt")] * 2)


if __name__ == "__main__":
    unittest.main()
