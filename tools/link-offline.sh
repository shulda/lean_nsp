#!/usr/bin/env bash
# Expose the compiled dependency overlay to a private, dependency-free Lake workspace.
set -euo pipefail
[[ $# == 1 ]]
dest=$(realpath "$1")
for p in "$dest/deps/lib/lean"/*; do
  name=${p##*/}
  if [[ -e "$dest/lean/lib/lean/$name" || -L "$dest/lean/lib/lean/$name" ]]; then
    echo "Sysroot collision: $name" >&2; exit 1
  fi
  ln -s "../../../deps/lib/lean/$name" "$dest/lean/lib/lean/$name"
done
