#!/usr/bin/env bash
# Create a disposable independently editable workspace from an exact source snapshot.
# This script is for the v2 bundle. For v1 use the scripts from the old source commit.
set -euo pipefail
[[ $# == 3 ]] || { echo "Usage: $0 SOURCE_CHECKOUT WORKSPACE BUNDLE" >&2; exit 2; }
src=$(realpath -- "$1"); work=$(realpath -m -- "$2"); bundle=$(realpath -- "$3")
[[ "$src" != "$work" ]] || { echo 'Workspace must differ from source checkout' >&2; exit 2; }
[[ -x "$bundle/lean/bin/lean" && -f "$bundle/meta/lake-manifest.json" ]] || { echo 'Missing v2 bundle' >&2; exit 2; }
for f in lean-toolchain lake-manifest.json; do cmp "$src/$f" "$bundle/meta/$f"; done
cmp "$src/tools/toolchain-lock.json" "$bundle/meta/toolchain-lock.json"
commit=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["lean_commit"])' "$bundle/meta/toolchain-lock.json")
"$bundle/lean/bin/lean" --version | grep -F "commit $commit"
# Check explicit prefetch requests are present (actual imports are checked by Lean).
while IFS= read -r mod; do
  path=${mod//./\/}.olean
  [[ -f "$bundle/lean/lib/lean/$path" ]] || { echo "Missing import: $mod; request an extended bundle" >&2; exit 1; }
done < <(python3 "$src/tools/dependency-roots.py" requested)
mkdir -p -- "$work"
[[ -z $(ls -A -- "$work") ]] || { echo 'Workspace must be empty; do not overwrite edits' >&2; exit 2; }
cp -a "$src/NspFormalization" "$src/NspFormalization.lean" "$src/Audit.lean" "$src/ExternalSmoke.lean" "$src/lean-toolchain" "$work/"
cp "$src/tools/lakefile.offline.toml" "$work/lakefile.toml"
printf '#!/usr/bin/env bash\nset -euo pipefail\ncd -- "$(dirname -- "${BASH_SOURCE[0]}")"\nexport PATH=%q:"$PATH"\nexec lake "$@"\n' "$bundle/lean/bin" > "$work/lake-local"
chmod +x "$work/lake-local"
printf 'Workspace initialized at %s\n' "$work"
