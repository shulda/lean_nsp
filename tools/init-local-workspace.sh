#!/usr/bin/env bash
# Create a disposable, independently editable offline build workspace.
# Usage: bash init-local-workspace.sh SOURCE_CHECKOUT WORKSPACE BUNDLE
set -euo pipefail
[[ $# == 3 ]] || { echo "Usage: $0 SOURCE_CHECKOUT WORKSPACE BUNDLE" >&2; exit 2; }
src=$(realpath -- "$1")
work=$(realpath -m -- "$2")
bundle=$(realpath -- "$3")
[[ "$src" != "$work" ]] || { echo 'Workspace must differ from source checkout' >&2; exit 2; }
[[ -f "$src/tools/lakefile.offline.toml" && -x "$bundle/lean/bin/lean" ]] || { echo 'Missing source configuration or offline Lean' >&2; exit 2; }
[[ $(cat "$src/lean-toolchain") == leanprover/lean4:v4.34.1 ]] || { echo 'Unexpected Lean pin' >&2; exit 2; }
"$bundle/lean/bin/lean" --version | grep -F 'commit 5045d0056413266e57c625dcd7c365b10e377c52'
[[ -e "$bundle/lean/lib/lean/Mathlib/Data/Fintype/Basic.olean" ]] || { echo 'Mathlib overlay not installed' >&2; exit 2; }
mkdir -p -- "$work"
[[ -z $(ls -A -- "$work") ]] || { echo 'Workspace must be empty (existing edits are never overwritten)' >&2; exit 2; }
cp -a -- "$src/NspFormalization" "$src/NspFormalization.lean" "$src/Audit.lean" "$src/lean-toolchain" "$work/"
cp -- "$src/tools/lakefile.offline.toml" "$work/lakefile.toml"
printf '#!/usr/bin/env bash\nset -euo pipefail\ncd -- "$(dirname -- "${BASH_SOURCE[0]}")"\nexport PATH=%q:"$PATH"\nexec lake "$@"\n' "$bundle/lean/bin" > "$work/lake-local"
chmod +x "$work/lake-local"
echo "Workspace initialized: $work"
echo "Build with: $work/lake-local --wfail build"
echo "Audit with: $work/lake-local env lean Audit.lean"
