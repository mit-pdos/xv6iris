"""Create a tiny lake probe: a main package, and an overlay package that re-checks the main
package's modules through symlinks with one module replaced.  Trivial modules only."""
import os
import subprocess
import sys

root = sys.argv[1]
TOOLCHAIN = "leanprover/lean4:v4.34.1\n"


def w(path, text):
    p = os.path.join(root, path)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w") as f:
        f.write(text)


# A dependency fetched by git (a local repository), as iris and lean-sail are.
w("gitdep/lean-toolchain", TOOLCHAIN)
w("gitdep/lakefile.toml", 'name = "gitdep"\n\n[[lean_lib]]\nname = "GitDep"\n')
w("gitdep/GitDep.lean", "def GitDep.k : Nat := 7\n")
# A dependency required by path, as the generated model is.
w("main/model/lean-toolchain", TOOLCHAIN)
w("main/model/lakefile.toml", 'name = "model"\n\n[[lean_lib]]\nname = "Model"\n')
w("main/model/Model.lean", "def Model.m : Nat := 5\n")

w("main/lean-toolchain", TOOLCHAIN)
w("main/lakefile.toml",
  'name = "mainpkg"\ndefaultTargets = ["Base"]\n\n'
  '[[require]]\nname = "gitdep"\ngit = "%s"\nrev = "main"\n\n'
  '[[require]]\nname = "model"\npath = "model"\n\n'
  '[[lean_lib]]\nname = "Base"\n' % os.path.join(root, "gitdep"))
w("main/Base.lean", "import Base.A\nimport Base.B\nimport Base.Elf\n")
w("main/Base/Elf.lean", "def Base.elf : Nat := 1\n")
w("main/Base/A.lean", "import GitDep\nimport Model\ndef Base.a : Nat := GitDep.k + Model.m\n")
w("main/Base/B.lean",
  "import Base.A\nimport Base.Elf\n"
  "theorem Base.b : Base.a + Base.elf = Base.elf + 12 := by unfold Base.a GitDep.k Model.m; omega\n")

# The overlay: its own lake package inside the main tree.
w("main/overlay/lean-toolchain", TOOLCHAIN)
w("main/overlay/lakefile.toml",
  'name = "ovpkg"\ndefaultTargets = ["Toy"]\npackagesDir = "../.lake/packages"\n\n'
  '[[require]]\nname = "gitdep"\ngit = "%s"\nrev = "main"\n\n'
  '[[require]]\nname = "model"\npath = "../model"\n\n'
  '[[lean_lib]]\nname = "Base"\n\n[[lean_lib]]\nname = "Toy"\n' % os.path.join(root, "gitdep"))
w("main/overlay/Base/Elf.lean", "def Base.elf : Nat := 2\n")
w("main/overlay/Toy.lean",
  "import Base.B\n"
  "theorem Toy.elf_two : Base.elf = 2 := rfl\n"
  "theorem Toy.uses_b : Base.a + 2 = 14 := Base.b\n")
for m in ("A", "B"):
    link = os.path.join(root, "main/overlay/Base", m + ".lean")
    if not os.path.islink(link):
        os.symlink(os.path.join("..", "..", "Base", m + ".lean"), link)
link = os.path.join(root, "main/overlay/Base.lean")
if not os.path.islink(link):
    os.symlink(os.path.join("..", "Base.lean"), link)

g = os.path.join(root, "gitdep")
if not os.path.isdir(os.path.join(g, ".git")):
    subprocess.run(["git", "init", "-q", "-b", "main"], cwd=g, check=True)
    subprocess.run(["git", "add", "-A"], cwd=g, check=True)
    subprocess.run(["git", "-c", "user.name=probe", "-c", "user.email=probe@localhost",
                    "commit", "-q", "-m", "probe"], cwd=g, check=True)
print("probe created under", root)
