#!/usr/bin/env bash
# Restore the CLI-only Lean 4.34.1 + Mathlib overlay produced by our workflows.
# Usage: bash restore-offline.sh DEST CORE_PART_00.zip CORE_PART_01.zip MATHLIB.zip
set -euo pipefail
if [[ $# != 4 ]]; then
  echo "Usage: $0 DEST CORE_PART_00.zip CORE_PART_01.zip MATHLIB.zip" >&2
  exit 2
fi
dest=$(realpath -m -- "$1")
p0=$(realpath -- "$2")
p1=$(realpath -- "$3")
math=$(realpath -- "$4")
mkdir -p -- "$dest"
if [[ -n $(ls -A -- "$dest") ]]; then
  echo "Destination must be empty: $dest" >&2
  exit 2
fi
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
unzip -p "$p0" core.part-00 > core.part-00
unzip -p "$p1" core.part-01 > core.part-01
unzip -p "$p0" parts.sha256 > parts.sha256
unzip -p "$p0" lean-core.sha256 > lean-core.sha256
cmp parts.sha256 <(unzip -p "$p1" parts.sha256)
cmp lean-core.sha256 <(unzip -p "$p1" lean-core.sha256)
sha256sum -c parts.sha256
cat core.part-00 core.part-01 > lean-core.tar.zst
sha256sum -c lean-core.sha256
if unzip -Z1 "$math" | grep -Fxq mathlib-foundations.tar.zst; then
  overlay=mathlib-foundations
else
  overlay=mathlib-overlay
fi
unzip -p "$math" "$overlay.tar.zst" > "$overlay.tar.zst"
unzip -p "$math" "$overlay.sha256" > "$overlay.sha256"
sha256sum -c "$overlay.sha256"
tar --no-same-owner --zstd -xf lean-core.tar.zst -C "$dest"
tar --no-same-owner --zstd -xf "$overlay.tar.zst" -C "$dest"
# Lake sets its own LEAN_PATH. For a local-only dependency-free Lake project,
# expose the precompiled overlay in the sysroot using relocatable symlinks.
# Do not modify the real project manifest or a globally installed toolchain.
for p in "$dest/mathlib"/*; do
  name=${p##*/}
  [[ $name != LICENSE.mathlib ]] || continue
  if [[ -e "$dest/lean/lib/lean/$name" || -L "$dest/lean/lib/lean/$name" ]]; then
    echo "Sysroot collision: $name" >&2
    exit 1
  fi
  ln -s "../../../mathlib/$name" "$dest/lean/lib/lean/$name"
done
bash "$dest/smoke-core.sh"
if [[ "$overlay" == mathlib-foundations ]]; then
  cat > "$work/Probe.lean" <<'LEAN'
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Basic.Countable.Basic
example (s : Finset Nat) : s ∪ ∅ = s := by simp
example : Finite (Fin 3 → Fin 2) := inferInstance
example : Countable (Fin 3 → Nat) := inferInstance
LEAN
  "$dest/lean/bin/lean" "$work/Probe.lean"
else
  bash "$dest/smoke-mathlib.sh"
fi
echo "Offline bundle ready at $dest"
echo "export PATH=\"$dest/lean/bin:\$PATH\""
