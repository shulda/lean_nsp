#!/usr/bin/env bash
# Run from a normal online Lake checkout. Do not execute lake update here.
set -euo pipefail
cd "$(dirname "$0")/.."
lake env true
python3 tools/verify-pins.py
python3 tools/dependency-roots.py mathlib > /tmp/nsp-mathlib-roots.txt
python3 tools/dependency-roots.py external > /tmp/nsp-external-roots.txt
mapfile -t roots < /tmp/nsp-mathlib-roots.txt
mapfile -t ext < /tmp/nsp-external-roots.txt
[[ ${#roots[@]} -gt 0 ]]
printf 'Mathlib roots: %s\n' "${#roots[@]}"
lake exe cache get "${roots[@]}"
# Build just the requested modules, never the entire Frontier aggregate.
args=()
for m in "${ext[@]}"; do [[ -z "$m" ]] || args+=("+$m:olean"); done
if (( ${#args[@]} )); then lake build "${args[@]}"; fi
