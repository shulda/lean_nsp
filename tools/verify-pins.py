#!/usr/bin/env python3
"""Verify every materialized Git dependency and the selected toolchain."""
import json
from pathlib import Path
import subprocess as sp

root = Path(__file__).resolve().parents[1]
lock = json.loads((root / 'tools/toolchain-lock.json').read_text())
manifest = json.loads((root / 'lake-manifest.json').read_text())
assert (root / 'lean-toolchain').read_text().strip() == lock['toolchain']
version = sp.check_output(['lean', '--version'], text=True).strip()
print(version)
assert f"commit {lock['lean_commit']}" in version, version
pins = {p['name'].strip('«»'): p['rev'] for p in manifest['packages']}
for name, key in [('cslib-frontier', 'frontier_commit'), ('cslib', 'cslib_commit'), ('mathlib', 'mathlib_commit')]:
    assert pins[name] == lock[key], (name, pins[name])
for name, rev in pins.items():
    path = root / manifest['packagesDir'] / name
    actual = sp.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()
    assert actual == rev, (name, actual, rev)
    if name in ('cslib-frontier', 'cslib', 'mathlib'):
        assert (path / 'lean-toolchain').read_text().strip() == lock['toolchain'], name
    print(name, actual)
print('PINNED_DEPS_OK')
