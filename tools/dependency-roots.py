#!/usr/bin/env python3
"""Find Mathlib cache roots and explicit external build roots for the pinned workspace.

Read Lean import headers, including module/public/meta/import all forms and
nested comments. Stop at the first non-header command. Lean/Lake itself remains
the authority on the actual dependency graph; an unresolved module fails closed.
"""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
MOD = re.compile(r"[\w«»'.]+", re.UNICODE)
IMP = re.compile(r'^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)$')


def imports(path):
    depth = 0
    for line in path.read_text(encoding='utf-8').splitlines():
        i = 0
        clean = ''
        while i < len(line):
            if line[i:i+2] == '/-':
                depth += 1
                i += 2
            elif depth and line[i:i+2] == '-/':
                depth -= 1
                i += 2
                clean += ' '
            elif not depth and line[i:i+2] == '--':
                break
            else:
                if not depth:
                    clean += line[i]
                i += 1
        clean = clean.strip()
        if not clean or clean in ('module', 'prelude'):
            continue
        m = IMP.fullmatch(clean)
        if m is None:
            break
        names = m.group(1).split()
        if not names or any(not MOD.fullmatch(n) for n in names):
            raise ValueError(f'Unsupported import in {path}: {line}')
        yield from names


def requested():
    return {s.strip() for l in (ROOT / 'tools/offline-imports.txt').read_text().splitlines()
            if (s := l.split('#', 1)[0].strip())}


def calculate():
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    package_dirs = [ROOT / manifest['packagesDir'] / p['name'].strip('«»')
                    for p in manifest['packages']]
    local = [ROOT / 'NspFormalization.lean', ROOT / 'Audit.lean', ROOT / 'ExternalSmoke.lean']
    local += sorted((ROOT / 'NspFormalization').rglob('*.lean'))
    direct = {m for f in local if f.exists() for m in imports(f)} | requested()
    math = set()
    seen = set()
    other = {m for m in direct if m.startswith(('Cslib.', 'CslibFrontier.'))}
    def visit(m):
        if m in seen:
            return
        seen.add(m)
        if m == 'Mathlib' or m.startswith('Mathlib.'):
            math.add(m)
            return
        if m.split('.')[0] in ('Init', 'Lean', 'Std', 'Lake'):
            return
        rel = Path(*m.split('.')).with_suffix('.lean')
        for d in [ROOT, *package_dirs]:
            f = d / rel
            if f.is_file():
                for n in imports(f):
                    visit(n)
                return
        raise ValueError(f'Cannot resolve source module {m}')
    for m in sorted(direct):
        visit(m)
    return sorted(math), sorted(other), sorted(requested())


if __name__ == '__main__':
    if len(sys.argv) != 2 or sys.argv[1] not in ('mathlib', 'external', 'requested'):
        raise SystemExit('usage: dependency-roots.py mathlib|external|requested')
    a, b, c = calculate() if sys.argv[1] != 'requested' else ([], [], sorted(requested()))
    print('\n'.join({'mathlib': a, 'external': b, 'requested': c}[sys.argv[1]]))
