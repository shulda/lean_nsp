#!/usr/bin/env python3
"""Read-only Lean source comparison against a verified CI source snapshot."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import zipfile


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def tracked(name):
    p = PurePosixPath(name)
    return (not any(part.startswith('.') for part in p.parts)
            and (p.suffix == '.lean' or name == 'lean-toolchain'))


def snapshot(path, expected):
    path = Path(path)
    if path.is_dir():
        def read(name):
            return (path / name).read_bytes()
        archive = read('source.zip')
        checksum = read('source.sha256')
        commit = read('source.commit')
    else:
        with zipfile.ZipFile(path) as outer:
            archive = outer.read('source.zip')
            checksum = outer.read('source.sha256')
            commit = outer.read('source.commit')
    actual = commit.decode().strip()
    if actual != expected:
        raise ValueError(f'Snapshot commit {actual} != expected {expected}')
    if hashlib.sha256(archive).hexdigest() != checksum.decode().split()[0]:
        raise ValueError('Snapshot SHA-256 mismatch')
    with zipfile.ZipFile(io.BytesIO(archive)) as src:
        return {p: blob(src.read(p)) for p in src.namelist()
                if not p.endswith('/') and tracked(p)}


def workspace(path):
    path = Path(path)
    if not (path / 'NspFormalization.lean').is_file():
        raise ValueError(f'Not a Lean NSP workspace: {path}')
    result = {}
    for directory, dirs, names in os.walk(path):
        dirs[:] = [d for d in dirs if not d.startswith(".")]
        for name in names:
            p = Path(directory) / name
            rel = p.relative_to(path).as_posix()
            if tracked(rel):
                result[rel] = blob(p.read_bytes())
    return result


def compare(local, remote, base=None):
    rows = []
    for p in sorted(local.keys() | remote.keys() | (base or {}).keys()):
        l, r = local.get(p), remote.get(p)
        if l == r:
            continue
        if base is None:
            status = 'local-only' if r is None else 'remote-only' if l is None else 'different'
        else:
            b = base.get(p)
            status = 'local-change' if r == b else 'upstream-change' if l == b else 'conflict'
        row = dict(path=p, status=status, local=l, remote=r)
        if base is not None:
            row['base'] = base.get(p)
        rows.append(row)
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('workspace')
    p.add_argument('snapshot', help='outer CI artifact ZIP, or extracted artifact directory')
    p.add_argument('commit', help='exact expected source.commit, checked via GitHub')
    p.add_argument('--base', help='original snapshot from which this workspace was made')
    p.add_argument('--base-commit', help='exact commit of --base')
    a = p.parse_args()
    if bool(a.base) != bool(a.base_commit):
        p.error('--base and --base-commit must be supplied together')
    try:
        local = workspace(a.workspace)
        remote = snapshot(a.snapshot, a.commit)
        base = snapshot(a.base, a.base_commit) if a.base else None
        rows = compare(local, remote, base)
    except (OSError, ValueError, KeyError, zipfile.BadZipFile) as e:
        p.exit(2, f'{e}\n')
    print(json.dumps(dict(workspace=str(Path(a.workspace).resolve()),
                          remote_commit=a.commit, base_commit=a.base_commit,
                          local_files=len(local), remote_files=len(remote),
                          differences=rows), indent=2))
    return 1 if rows else 0


if __name__ == '__main__':
    raise SystemExit(main())
