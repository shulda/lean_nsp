#!/usr/bin/env bash
# Build archive parts only after the regular pinned build and named audit pass.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
out="$root/.offline-out"
[[ ! -e "$out" ]]
mkdir "$out"
stage=$(mktemp -d); scratch=$(mktemp -d); trap 'rm -rf -- "$stage" "$scratch"' EXIT
python3 tools/pack-offline.py "$stage"
# Validate the actual archive after extraction, not just the online workspace.
tar -I 'zstd -T2 -5' -cf "$out/bundle.tar.zst" -C "$stage" .
(cd "$out"; sha256sum bundle.tar.zst > bundle.sha256; split -b 300M -d -a 2 bundle.tar.zst bundle.part-; sha256sum bundle.part-* > bundle.parts.sha256)
# The staging files are hard links where possible. Drop before the clean test.
rm -rf -- "$stage"
# This is an ephemeral hosted job, after the ordinary pinned build and cache save.
# Free only its generated dependency/build data before the independent extraction.
if [[ ${GITHUB_ACTIONS:-} == true ]]; then
  rm -rf -- "$root/.lake/packages" "$root/.lake/build" "$HOME/.cache/mathlib"
fi
mapfile -t parts < <(cd "$out"; printf '%s\n' bundle.part-*)
[[ ${#parts[@]} -le 12 ]] || { echo 'More than 12 parts: expand upload matrix' >&2; exit 1; }
for p in "${parts[@]}"; do
  d="$out/part-${p##*-}"; mkdir "$d"
  mv "$out/$p" "$d/$p"
  cp "$out/bundle.parts.sha256" "$out/bundle.sha256" "$d/"
  (cd "$d"; zip -q -0 "$scratch/${p}.zip" "$p" bundle.parts.sha256 bundle.sha256)
done
rm "$out/bundle.tar.zst"
# CI verifies restoration and local Lake with networking disabled. Fresh HOME and no online packages.
sudo unshare --net -- runuser -u "$(id -un)" -- env -i HOME="$scratch/home" PATH=/usr/bin:/bin bash -c '
  set -euo pipefail
  mkdir -p "$1/home"
  bash "$2/tools/restore-offline-v2.sh" "$1/bundle" "$1"/bundle.part-*.zip
  bash "$2/tools/init-local-workspace.sh" "$2" "$1/work" "$1/bundle"
  "$1/work/lake-local" --wfail build
  "$1/work/lake-local" env lean Audit.lean
  "$1/work/lake-local" env lean ExternalSmoke.lean | tee "$1/external.log"
  python3 "$2/tools/check-external-axioms.py" "$1/work/ExternalSmoke.lean" "$1/external.log"
  printf "example : False := by trivial\n" > "$1/work/Broken.lean"
  if "$1/work/lake-local" env lean Broken.lean; then echo "invalid theorem accepted"; exit 1; fi
' _ "$scratch" "$root"
printf 'parts=%s\n' "${#parts[@]}" >> "$GITHUB_OUTPUT"
echo "OFFLINE_CLEAN_BUILD_OK parts=${#parts[@]}"
