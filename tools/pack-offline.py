#!/usr/bin/env python3
"""Assemble pinned compiled dependencies and the CLI toolchain (no native SDK).

Copy or hard-link ordinary files into a fresh staging directory, preserving
package attribution and failing on differing collisions. Run only on a
successful online build with the ordinary manifest.
"""
import filecmp
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys

ROOT = Path(__file__).resolve().parents[1]
if len(sys.argv) != 2:
    raise SystemExit('usage: pack-offline.py STAGING_DIR')
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
assert not any(out.iterdir()), f'nonempty staging directory: {out}'
prefix = Path(sp.check_output(['lean', '--print-prefix'], text=True).strip()).resolve()
manifest = json.loads((ROOT / 'lake-manifest.json').read_text())

def install(src, dst):
    src = src.resolve(strict=True)
    if dst.exists():
        if not filecmp.cmp(src, dst, shallow=False):
            raise RuntimeError(f'differing file collision: {dst}')
        return
    dst.parent.mkdir(parents=True, exist_ok=True)
    try:
        os.link(src, dst)
    except OSError:
        shutil.copy2(src, dst)


def compiled(p):
    return (p.is_file() and ('.olean' in p.name or p.name.endswith('.ilean') or
            p.name.endswith('.ir') or p.name.endswith('.ir.sig') or '.so' in p.name))


def copy_tree_filtered(src, dst):
    count = 0
    for p in src.rglob('*'):
        if compiled(p):
            install(p, dst / p.relative_to(src))
            count += 1
    return count


def licenses(src, target, tracked=False):
    files = ([src / p for p in sp.check_output(['git', '-C', str(src), 'ls-files', '-z']).decode().split('\0') if p]
             if tracked else list(src.iterdir()))
    count = 0
    for p in files:
        if p.name.upper().startswith(('LICENSE', 'LICENCE', 'NOTICE', 'COPYING', 'COPYRIGHT')):
            if p.is_file():
                install(p, target / p.relative_to(src))
                count += 1
            elif p.is_dir() and not tracked:
                for f in p.rglob('*'):
                    if f.is_file():
                        install(f, target / f.relative_to(src))
                        count += 1
    if not count:
        raise RuntimeError(f'No licensing file found for {src}')
    return count


for binary in ('lean', 'lake'):
    install(prefix / 'bin' / binary, out / 'lean/bin' / binary)
print('Core files:', copy_tree_filtered(prefix / 'lib/lean', out / 'lean/lib/lean'))
for p in (prefix / 'lib').iterdir():
    if p.is_file() and '.so' in p.name and not any(s in p.name for s in ('LLVM', 'clang')):
        install(p, out / 'lean/lib' / p.name)
licenses(prefix, out / 'licenses/lean')
for pkg in manifest['packages']:
    name = pkg['name'].strip('«»')
    src = ROOT / manifest['packagesDir'] / name
    lib = src / '.lake/build/lib/lean'
    count = copy_tree_filtered(lib, out / 'deps/lib/lean') if lib.is_dir() else 0
    if count:
        n = licenses(src, out / 'licenses' / name, tracked=True)
        print(f'{name}: {count} compiled files, {n} license/notice files')
    else:
        print(f'{name}: no compiled files, not distributed')
for path in ('lean-toolchain', 'lake-manifest.json', 'tools/toolchain-lock.json', 'tools/offline-imports.txt'):
    install(ROOT / path, out / 'meta' / Path(path).name)
(out / 'meta/source.commit').write_text(sp.check_output(['git', 'rev-parse', 'HEAD'], text=True))
print('OFFLINE_STAGING_OK')
