#!/usr/bin/env python3
"""Export explicitly selected public source files into a checksummed transfer packet."""
import argparse
import base64
import json
from pathlib import Path, PurePosixPath
import re

from workspace_status import blob


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('workspace', type=Path)
    p.add_argument('output', type=Path)
    p.add_argument('--base-commit', required=True)
    p.add_argument('paths', nargs='+', help='Explicit relative repository paths; no globs or deletions')
    args = p.parse_intermixed_args()
    if not re.fullmatch(r'[0-9a-f]{40}', args.base_commit):
        p.error('base-commit must be the full intended Git parent SHA')
    root = args.workspace.resolve(strict=True)
    files = []
    seen = set()
    for name in args.paths:
        rel = PurePosixPath(name)
        if rel.is_absolute() or '..' in rel.parts or rel.as_posix() != name or name in seen:
            p.error(f'Invalid or repeated relative path: {name}')
        file = (root / name).resolve(strict=True)
        if not file.is_relative_to(root) or not file.is_file():
            p.error(f'Not a regular workspace file: {name}')
        # Never include the scratch Lake manifest, cache, private prose, or credentials
        # by a directory-wide scan. Paths must be deliberately selected by the caller.
        if not (name.endswith('.lean') and rel.name != 'lakefile.lean' and
                (len(rel.parts) == 1 or rel.parts[0] == 'NspFormalization') or
                name in ('AGENTS.md', 'README.md') or
                rel.parts[0] == 'tools' and rel.suffix in ('.py', '.sh', '.toml', '.md', '.js')):
            p.error(f'Path outside public source/tooling allowlist: {name}')
        data = file.read_bytes()
        data.decode('utf-8')  # public source/text only
        encoded = base64.b64encode(data).decode('ascii')
        files.append({'path': name, 'sha': blob(data), 'base64': [encoded[i:i+2048]
                      for i in range(0, len(encoded), 2048)]})
        seen.add(name)
    packet = {'version': 1, 'repository': 'shulda/lean_nsp', 'base_commit': args.base_commit, 'files': files}
    # Chunked base64 prevents very long rendered lines in the file reader.
    args.output.write_text(json.dumps(packet, indent=2, ensure_ascii=True) + '\n')
    print(f'{len(files)} files, {args.output.stat().st_size} bytes, base {args.base_commit}')
    for f in files:
        print(f['sha'], f['path'])


if __name__ == '__main__':
    main()
