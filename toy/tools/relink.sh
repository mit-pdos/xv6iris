#!/usr/bin/env bash
# toy/tools/relink.sh -- (re)create the overlay's links.
#
# The overlay `toy/` is a second lake package that re-checks the main tree's `MachCSL/` with a
# few files replaced.  `toy/MachCSL/` holds one symbolic link per file of `../MachCSL/`, except
# the files listed in `toy/REPLACED`, which are regular files of the overlay.  Lake compiles a
# linked file again, against the replaced ones.
#
# Run from anywhere; idempotent.  It
#   * creates a link for every `MachCSL/**/*.lean` of the main tree that is not replaced,
#     for `MachCSL.lean`, and for the few files outside `MachCSL/` that it imports (`extra`);
#   * removes a link whose target is gone;
#   * fails if a file listed in `toy/REPLACED` is not a regular file of the overlay (it is
#     missing, or still a link), or if a regular file that shadows a main-tree file is not
#     listed.
# It prints the counts: linked, replaced, new (overlay-only regular files).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."          # toy/
main=..
replaced_list=REPLACED
declare -A replaced=()
while IFS= read -r line; do
  line="${line%%#*}"; line="$(echo "$line" | tr -d '[:space:]')"
  [ -n "$line" ] && replaced["$line"]=1
done < "$replaced_list"

# Files outside MachCSL/ that a module of MachCSL/ imports.  One so far: MachCSL/UMemMisPlan.lean
# imports Xv6.UmodeArith, a file of pure bit-vector arithmetic.  toy/lakefile.toml has a library
# `Xv6` whose globs name exactly these.
extra="Xv6/UmodeArith.lean"

bad=0
for f in "${!replaced[@]}"; do
  if [ ! -f "$f" ] || [ -L "$f" ]; then
    echo "relink: $f is listed in toy/REPLACED but is not a regular file of the overlay"; bad=1
  fi
done
[ "$bad" -eq 0 ] || exit 1

linked=0
while IFS= read -r src; do
  rel="${src#"$main"/}"                          # MachCSL/Dev/Uart.lean
  if [ -n "${replaced[$rel]:-}" ]; then continue; fi
  if [ -e "$rel" ] && [ ! -L "$rel" ]; then
    echo "relink: $rel is a regular file of the overlay but is not listed in toy/REPLACED"; bad=1
    continue
  fi
  mkdir -p "$(dirname "$rel")"
  depth="$(echo "$rel" | tr -cd '/' | wc -c)"   # directories below toy/
  up=""; for _ in $(seq 0 "$depth"); do up="../$up"; done
  ln -sfn "$up$rel" "$rel"
  linked=$((linked+1))
done < <(find "$main/MachCSL" -name '*.lean' -type f | sort; echo "$main/MachCSL.lean";
         for x in $extra; do echo "$main/$x"; done)
[ "$bad" -eq 0 ] || exit 1

# links whose target is gone
while IFS= read -r l; do
  if [ ! -e "$l" ]; then rm "$l"; echo "relink: removed dangling link $l"; fi
done < <(find MachCSL MachCSL.lean Xv6 -type l 2>/dev/null)

new=$(find MachCSL -name '*.lean' -type f | while IFS= read -r f; do
        [ -n "${replaced[$f]:-}" ] || echo "$f"; done | wc -l)
echo "relink: $linked linked, ${#replaced[@]} replaced, $new new"
