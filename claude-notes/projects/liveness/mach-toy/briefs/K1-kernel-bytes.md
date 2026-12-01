# Task K1: the toy kernel's bytes and the decode fact of each instruction

You replace the kernel image of the overlay by a toy kernel of 15 instructions and prove,
for each instruction, the fact that MachCSL's instruction rules need about it.  It is the
last piece of stage M0 of lane `mach-toy`.

Read first: `claude-notes/projects/liveness/WRITING.md` (it governs comments and docstrings
too), `claude-notes/projects/liveness/mach-toy/plan.md` ("The kernel"), and `toy/lakefile.toml`
with `toy/tools/relink.sh`.  Work only in your worktree.  Do not change a lakefile, a
manifest or any file outside `toy/`.

## What the overlay is

`toy/` is a second lake package.  `toy/MachCSL/` holds a symbolic link to every file of
`MachCSL/` of the main tree, except the files listed in `toy/REPLACED`, which are regular
files of the overlay.  Lake compiles the linked files again against the replaced ones.  Build
there with `cd toy && LEAN_NUM_THREADS=4 lake build <target>`.  `lake build MachToy` builds
what only the toy has; `lake build +MachCSL.Lang` builds one module of the re-checked
framework.

## The kernel

Every hart starts at `0x80000000` in machine mode.  The flag is the 8-byte word at
`0x80001000`, beyond the image's bytes, so it is zero at every power-on.

| address | instruction | word (proposed) |
|---|---|---|
| `80000000` | `auipc t1, 0x1` | `0x00001317` |
| `80000004` | `csrr t0, mhartid` | `0xF14022F3` |
| `80000008` | `beqz t0, +0x14` (to `8000001c`) | `0x00028A63` |
| `8000000c` | `ld t2, 0(t1)` | `0x00033383` |
| `80000010` | `beqz t2, -4` (to `8000000c`) | `0xFE038EE3` |
| `80000014` | `j +4` (to `80000018`) | `0x0040006F` |
| `80000018` | `j .` | `0x0000006F` |
| `8000001c` | `lui t3, 0x10000` | `0x10000E37` |
| `80000020` | `li t2, 0x41` | `0x04100393` |
| `80000024` | `sb t2, 0(t3)` | `0x007E0023` |
| `80000028` | `li t2, 0x42` | `0x04200393` |
| `8000002c` | `sb t2, 0(t3)` | `0x007E0023` |
| `80000030` | `li t2, 1` | `0x00100393` |
| `80000034` | `sd t2, 0(t1)` | `0x00733023` |
| `80000038` | `j .` | `0x0000006F` |

`t0`, `t1`, `t2`, `t3` are `x5`, `x6`, `x7`, `x28`.  The words were encoded by hand and are
not checked: the model's decoder is the judge.  If a word does not decode to the instruction
in its row, fix the word and say so in your report.  Bytes are little-endian.

## What to produce

1. `toy/MachCSL/KernelElf.lean`, a regular file in place of the link, with the declarations
   of the main tree's `MachCSL/KernelElf.lean` that other files use (`elfBase`, `elfEnd`,
   `elfMemEnd`, `pages`, `rowByte`, `elfByte`; keep the row format).  `elfBase` is
   `0x80000000` and `elfEnd` is `0x8000003c`.  Add `MachCSL/KernelElf.lean` to
   `toy/REPLACED` and run `toy/tools/relink.sh`; it must print `288 linked, 1 replaced, 0 new`.
2. `toy/MachToy/Kernel.lean`, replacing the placeholder: the kernel's addresses as named
   constants, and for each of the 15 instructions the pure fact that its four bytes of the
   boot image decode to it, in the form the instruction rules consume.  Find that form in
   the main tree: `MachCSL/Instr.lean` (`instr`, `instrBytes`, `decodesTo`),
   `MachCSL/DecodeBridge.lean`, and how xv6 states its code facts (`Xv6/CodeEntry.lean`,
   `Xv6/KernelText.lean` with `kernelText` and `text_instr`, `Xv6/CodeTactics.lean`).  Also
   the facts about the boot image the proofs will need: the byte at each code address
   (through `bootImage_get?`), and that the eight bytes of the flag are zero.
3. If it needs only linked files: the toy's text resource and the lemma that gives
   `instr pc false i` from it for each instruction, the counterparts of `kernelText` and
   `text_instr`.  If it needs more than that, stop at item 2 and say what is missing.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green, and so is
  `lake build +MachCSL.Lang`, which now re-checks the framework's base against the toy's
  image.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  `decide +kernel` is what the main tree uses on image bytes and is allowed.
- The hypothesis this task tests: the linked `MachCSL/` re-checks against a different image
  with no change.  It is refuted if a linked file of `MachCSL.Lang`'s cone fails; then stop
  and report the file and the error, and do not edit the linked file.

## Report

Your branch; the files; the names of the decode facts and of the text lemma; which proposed
words you had to fix; the wall time of `lake build MachToy`; anything that surprised you.
