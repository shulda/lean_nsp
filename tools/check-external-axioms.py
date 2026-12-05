#!/usr/bin/env python3
"""Fail closed on missing named audit entries or axioms outside the project allowlist."""
import re
import sys
from pathlib import Path

if len(sys.argv) != 3:
    raise SystemExit('usage: check-external-axioms.py PROBE.lean LEAN.log')
expected = set(re.findall(r'^#print axioms\s+(\S+)\s*$', Path(sys.argv[1]).read_text(), re.M))
log = Path(sys.argv[2]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
seen = set()
for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log, re.S):
    name, axioms = m.groups()
    if name not in expected:
        continue
    used = {a.strip() for a in (axioms or '').split(',') if a.strip()}
    if not used <= allowed:
        raise SystemExit(f'{name}: forbidden axioms {used - allowed}')
    seen.add(name)
if not expected or seen != expected:
    raise SystemExit(f'missing axiom audit results: {expected - seen}')
print(f'EXTERNAL_AXIOMS_OK: {len(seen)} declarations')
