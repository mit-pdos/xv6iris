#!/usr/bin/env python3
"""THE DELETION GREP of stage series U (notes/progress/U-plan.md §4 "Final acceptance" item 6; U-final.md §10):
no CODE in Weak/ (nor in the CI scripts and the cone/audit tools) names a construct series U deleted.

Token-level, over code only: Lean comments, docstrings and string literals are blanked first (a comment may name a
deleted module as PROVENANCE), `#` comments of the shell scripts likewise, and .md files are not read.  A token
matches when no word character precedes or follows it, so a dotted occurrence (`def SailK.aluVal`,
`Prog.lit_mpFF`) is a hit too.  The tokens are the "What is deleted" column of plan §1, §4 item 6's list, every
deleted module name and the deleted verdict families.  Then item 1's 68 (its plan §4.2, from the deletion list of
its §3.2): the havoc half `NoErrF` before item 1, the seven program covers that proved it and what only they used
(in SailKCover, SailKCoverL, the deleted SailKCoverMp, SailKJal and the row files; the scope cover `covS` stays).
Then item 2's lane SPEC (notes/progress/I2.md): the fixed-hook spec twins and bridges (the spec of runs, the Sail
instance, the scope, the run builder and the non-vacuity witnesses exist once, at a reservation predicate), with the
special `abbrev xr` (the bare `xr` is too short to be a token).  Then item 2's lane K: the fixed-hook emission (the
three text macros, `bndStep`/`hnodeStep`/`pstepV2` and the special `def hstep`: the name `hstep` itself survives as
SailL's step relation), the Emit ties, the walker and inversion bridges, the fixed-hook kit (`KStepX`, `KStep`, the
fixed `K*` statements, `kfix%` and its 42 `<class>_class` copies, `sc_class`, `amo_class`) and the fixed cycle cut
(`cyHead`, `riscvStep_split`, `cyHeadP_opaque`): the emission and every class lemma exist once, at a reservation
predicate `P`.  The token `match_reservation` not followed by `._rp` is not a deleted construct but the model's
fixed-hook wrapper of the SC's check: no code here may name it except as its `subst_cone%` copy
`match_reservation._rp` (the bare hook `xv6_resv_matches` is named on purpose by SailExec's `subst_cone%` and its tie
`riscvStepP_opaque`; lint's hook guard checks that no other root reaches it).  Then item 3's lane D: the second
dispatcher `KStepI`/`kstepI_sound` and its side condition `KSide`, SailLLeaf's dispatchers `load_class`/`store_class`/
`br_class` and its value copies `itypeV`/`shiftV`/`rtypeV`/`btypeC`: the class lemmas are dispatched once
(`Cor.kstepU` over SailKStepI's per-form lemmas).  Then item 3's lane G: `ExOkL` and what only it used (`exOk`,
`exOk_mono`, CplExec's `exOkB`/`exOkLB`/`exOkL_of`): the walker tests Emit's own exclusive-access guards, so
`walk_run` takes nothing from the instance.  Then item 5: `splitTso`, the oracle's FENCE.TSO rewriting of the cycle
(the walker's barrier arm emits the parked half).  Then item 4's merges: the second adequacy file `SailLAdeqPi` (its
theorem is THE escape adequacy in SailLAdeq), the cover copy `cover_aux` and `obsL0_nsL`/`filterMap_nsL0`, the row
wrappers `adeqA`/`adeqW` with RowA's `lowW_of_lowSt` and RowD's `qLD_low`/`qWW_low`/`qRR_low` (one `Hart.adeq_row`
over `Hart.LowW`), RowH's `hartLCo` and Hart's `bneNextI` (one op-generic `Hart.hartLC`), and `loadRun_ifv` (the
`vi = 0` copy of `loadRunV_ifv`: Machine.lean has one run-level read).

Usage: tools/ci/delgrep_weak.py [REPO]      (default: this checkout).  Run by tools/ci/lint.sh.
Exit status 1 iff a code hit is found.
"""
import re, sys, os, glob
root = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# the plan's list (§4 item 6) + the rest of §1's "What is deleted" column; then item 1's (its plan §4.2); then item 2's
# (SPEC's 16, K's 35: its DESIGN rev 2 §4.4); then item 3's (lane D's 10, lane G's 6: its DESIGN rev 2 §4.4); then
# item 5's 1 (`splitTso`); then item 4's 13 (M-ADEQ's 1, M-COVER's 3, M-ROW's 8, FZ's 1: its DESIGN rev 2 §4.4)
TOK = r'''litStep litStepF Weak\.Mini Ref\.Instr RefProg asmInstr asmProg encF MProg wpPF PF\.adequacy OwnA\w* HartLift
wpHP aluVal brCond memEv_of_memEvS memEv keepE quietL quietLab qPost qPosts instrR ctrlP regWP ldF3 stF3
lEnc sEnc aEnc rEnc bEnc jEnc uEnc wEnc fenceEnc lwEnc wk_eq_wkX wk_bridge bridge_cont bridge_sil sNext
validRun_solo reachH translationOff refFinalMem refRow refObsLoad machRow streamStep validRun_lift LRmw
finalMemOf Mach\.finalMem toBytes bytesVal byteList bv8 drefM stepI symRun XI fence_ww fence_r_rw fence_rw_rw
fence_r_r atEnd wp_spinE PFRun\.done litDone MachExplore MachSound MachComplete MachSail MachCerts MachCert
MachNota MachTornWit LitProg SailLProg LitmusOracle LitmusParse RefCheck RefTests RefLitmus RefLitmus2 RefX
RefOps CoreKit\w* CoreLit\w* CoreDefs CoreRun CoreAdeq kitAdeq sim_[a-z]\w* lit_\w+ refFromLit\w* refLit_\w+
refChk\w* memStep\.rmw SailS0Fetch SailS0Mp SailS0Run SailS0Emit SailKMp sail_mpFF_K wk_frame imgF psF txF
exists_sound forbid_sound probe_sound certOk_sound explorerStep_sound promisesFirst
SailLAdeqPi
NoErrF NoErrFP noErrF_of_P noErrFP_of_cover noErrF_of_cover cover_runs noHavoc noHavoc_of progRun_of_solo
noErrF_lines noErrFP_lines progCover_line covL lineOk linesOk linesOk_get addrB pinV_none pins_end pins_wrX
SailKCoverMp covMp0 covMp1 cover_mp0 cover_mp1 covLine cover_line LineStep cover_lbDatas lineOkA linesOkA
linesOkA_get progCover_lineA noErrF_linesA walkC_ofA walkC_of_KA walk_line amoOk notCas covX covX_next covX_cover
walkC_of_KX lrScSc_cover lbLrsc_cover0 lbLrsc_cover1 pinsW covCo cover_co noErrFP_co CoI walkC_of_K
walkC_of_KStepP jSelf_classP jSelf_class jTgt_zero invLbD invMpA0 invMpA1 invDR0 invDR1 invSca coI1 coI2 amoB
amoAddr_of notCas_ne \w+_noErrFP?
cover_aux obsL0_nsL filterMap_nsL0
RvwmoExec rvwmoExecP_opaque rvwmoExec_erase pstepV2_shape anyFab_pstepV2P_opaque pstepV2_tsBlind pstepV2_fab
rvwmo_complete_sail rvwmo_forbid_of_sail inScope_of_scope inScopeO_of_scope exec_of exec_ran mach_ran ExecRan
MachRan
KStepI kstepI_sound KSide load_class store_class br_class itypeV shiftV rtypeV btypeC
adeqA adeqW lowW_of_lowSt qLD_low qWW_low qRR_low hartLCo bneNextI
bndStep hnodeStep bnd_text% hnode_text% hstep_text% bndStepP_opaque hnodeStepP_opaque hstepP_opaque
pstepV2P_opaque pstepV2 pstepV2_bnd pstepV2_park pstepV2_of_P pstepV2P_of pstepV2_scBnd KStepX KStep
KStepXP_opaque KStepP_opaque KStepP\.fix kfix% KLoad KStore KAluI KAluR KBr KAmo KAmoP\.fix sc_class amo_class
cyHead riscvStep_split cyHeadP_opaque match_reservation(?!\._rp)
ExOkL exOk exOk_mono exOkB exOkLB exOkL_of
splitTso
loadRun_ifv
(?:lr|lui|addiw|ld|sub|sll|slt|sltu|xor|srl|sra|or|and|add|addi|slti|sltiu|xori|andi|slli|srli|srai|sw|lw|lb|lh|lbu|lhu|lwu|sb|sh|jal|fence_tso|fence|ori|beq|bne|blt|bge|bltu|bgeu|sd)_class'''.split()
pats = [(t, re.compile(r'(?<![\w])' + t + r'(?![\w])')) for t in TOK]
SPECIAL = [('def wk ', re.compile(r'\bdef\s+wk\s')), ('theorem sep', re.compile(r'\btheorem\s+sep\b')),
           ('abbrev xr', re.compile(r'\babbrev\s+xr\b')), ('def hstep', re.compile(r'\bdef\s+hstep\s'))]
def strip(s):
    out = []; i = 0; d = 0; n = len(s)
    while i < n:
        if s.startswith('/-', i): d += 1; i += 2; out.append('  '); continue
        if d > 0:
            if s.startswith('-/', i): d -= 1; i += 2; out.append('  '); continue
            out.append('\n' if s[i] == '\n' else ' '); i += 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i); j = n if j < 0 else j; out.append(' ' * (j - i)); i = j; continue
        if s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            out.append('"' + ' ' * (j - i - 1) + '"'); i = j + 1; continue
        out.append(s[i]); i += 1
    return ''.join(out)
files = sorted(glob.glob(os.path.join(root, 'Weak/**/*.lean'), recursive=True)) + [os.path.join(root, 'Weak.lean')]
files += sorted(glob.glob(os.path.join(root, 'tools/ci/*.sh'))) + [os.path.join(root, 'tools/cone/Cone.lean'), os.path.join(root, 'tools/audit/Audit.lean')]
hits = 0
for f in files:
    raw = open(f).read()
    code = strip(raw) if f.endswith('.lean') else '\n'.join(l.split('#')[0] for l in raw.split('\n'))
    for ln, (cl, rl) in enumerate(zip(code.split('\n'), raw.split('\n')), 1):
        for name, p in pats + SPECIAL:
            if p.search(cl):
                print(f'{os.path.relpath(f, root)}:{ln}: [{name}] {rl.strip()[:140]}'); hits += 1
print(f'delgrep: {len(files)} files, {len(TOK) + len(SPECIAL)} tokens, {hits} code hit(s)')
sys.exit(1 if hits else 0)
