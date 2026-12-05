#!/usr/bin/env bash
# Restore split, checksum-verified bundle from a single successful CI run.
# Usage: bash tools/restore-offline-v2.sh DEST PART-00.zip PART-01.zip ...
set -euo pipefail
[[ $# -ge 2 ]] || { echo "Usage: $0 DEST PART-00.zip ..." >&2; exit 2; }
script_dir=$(cd "$(dirname "$0")" && pwd)
dest=$(realpath -m "$1"); shift
mkdir -p "$dest"
[[ -z $(ls -A "$dest") ]] || { echo "Destination must be empty" >&2; exit 2; }
work=$(mktemp -d); trap 'rm -rf -- "$work"' EXIT
for zip in "$@"; do
  zip=$(realpath "$zip")
  mapfile -t parts < <(unzip -Z1 "$zip" | grep -Ex 'bundle\.part-[0-9][0-9]')
  [[ ${#parts[@]} == 1 ]] || { echo "Wrong part archive $zip" >&2; exit 1; }
  part=${parts[0]}
  [[ ! -e "$work/$part" ]] || { echo "Duplicate $part" >&2; exit 1; }
  unzip -p "$zip" "$part" > "$work/$part"
  for checksum in bundle.parts.sha256 bundle.sha256; do
    if [[ -f "$work/$checksum" ]]; then
      cmp "$work/$checksum" <(unzip -p "$zip" "$checksum")
    else
      unzip -p "$zip" "$checksum" > "$work/$checksum"
    fi
  done
done
cd "$work"
sha256sum --strict -c bundle.parts.sha256
mapfile -t parts < <(awk '{print $2}' bundle.parts.sha256)
[[ ${#parts[@]} == $# ]]
cat "${parts[@]}" > bundle.tar.zst
sha256sum --strict -c bundle.sha256
tar --no-same-owner --zstd -xf bundle.tar.zst -C "$dest"
bash "$script_dir/link-offline.sh" "$dest"
commit=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["lean_commit"])' "$dest/meta/toolchain-lock.json")
"$dest/lean/bin/lean" --version | grep -F "commit $commit"
"$dest/lean/bin/lake" --version
printf 'OFFLINE_BUNDLE_RESTORED %s\n' "$dest"
