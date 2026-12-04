#!/usr/bin/env python3
"""Read-only Lean source comparison. No network or changes to the workspace."""
import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import sys
import zipfile


def tracked(name):
    p = PurePosixPath(name)
    return (p.suffix == '.lean' and p.name != 'lakefile.lean'
            and not p.is_absolute() and not any(x.startswith('.') for x in p.parts)
            and (len(p.parts) == 1 or p.parts[0] == 'NspFormalization'))


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def read_manifest(path):
    if path.is_dir():
        files = list(path.glob('*.lean')) + list((path / 'NspFormalization').rglob('*.lean'))
        return None, {p.relative_to(path).as_posix(): blob(p.read_bytes())
                      for p in files if p.is_file() and tracked(p.relative_to(path).as_posix())}
    with zipfile.ZipFile(path) as artifact:
        data = artifact.read('source.zip')
        expected = artifact.read('source.sha256').decode().split()[0]
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f'Bad source archive checksum: {path}')
        commit = artifact.read('source.commit').decode().strip()
        if not re.fullmatch(r'[0-9a-f]{40}', commit):
            raise ValueError(f'Bad source commit: {path}')
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        return commit, {name: blob(archive.read(name)) for name in archive.namelist() if tracked(name)}


def compare(local, remote, base=None):
    rows = []
    for path in sorted(local.keys() | remote.keys() | (base or {}).keys()):
        l, r = local.get(path), remote.get(path)
        if l == r:
            continue
        b = base.get(path) if base is not None else None
        if base is None:
            status = 'remote-only' if l is None else 'local-only' if r is None else 'different'
        else:
            status = 'remote-change' if l == b else 'local-change' if r == b else 'conflict'
        rows.append(dict(path=path, status=status, local=l, remote=r, base=b))
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('workspace', type=Path)
    p.add_argument('remote', type=Path, help='Verified CI artifact ZIP or source directory')
    p.add_argument('--base', type=Path, help='Original worker snapshot for a three-way comparison')
    p.add_argument('--expect-remote', help='Exact source.commit (a PR checkout may be a merge commit)')
    p.add_argument('--json', action='store_true')
    p.add_argument('--require-clean', action='store_true')
    args = p.parse_args()
    if not args.workspace.is_dir():
        p.error('workspace must be a directory')
    _, local = read_manifest(args.workspace)
    commit, remote = read_manifest(args.remote)
    base_commit, base = read_manifest(args.base) if args.base else (None, None)
    if args.expect_remote and commit != args.expect_remote:
        p.error(f'Expected source commit {args.expect_remote}; got {commit}')
    changes = compare(local, remote, base)
    report = dict(remote_commit=commit, base_commit=base_commit, local_files=len(local),
                  remote_files=len(remote), changes=changes)
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(f'Local: {len(local)} files; remote: {len(remote)} files at {commit or args.remote}')
        if args.base:
            print(f'Base: {base_commit or args.base}')
        for row in changes:
            print(f"{row['status']:14} {row['path']}")
        print(f'{len(changes)} differences. No files modified.')
    return int(args.require_clean and bool(changes))


if __name__ == '__main__':
    sys.exit(main())
