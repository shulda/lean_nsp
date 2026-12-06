#!/usr/bin/env python3
"""Package and restore a *successful pinned CI* project's Lean import artifacts.

This is not a Lake cache, a dependency bundle, or evidence of proof checking.
Callers must authenticate the successful CI run and its exact Git tree first.
Restore only into a fresh offline workspace initialized from that source tree.
No Lake traces, native executables, dependency caches or arbitrary paths are copied.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import tempfile
import zipfile

ROOT = 'NspFormalization'
PINS = ('lean-toolchain', 'lake-manifest.json', 'tools/toolchain-lock.json')
WORK_FILES = ('Audit.lean', 'ExternalSmoke.lean', 'lean-toolchain')
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
MAX_ZIP = 400 * 1024**2
MAX_BYTES = 2 * 1024**3
HEX40 = re.compile(r'[0-9a-f]{40}\Z')
HEX64 = re.compile(r'[0-9a-f]{64}\Z')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1024**2), b''):
            h.update(chunk)
    return h.hexdigest()


def git_hash(kind, data):
    return hashlib.sha1(f'{kind} {len(data)}\0'.encode() + data).hexdigest()


def git(root, *args):
    return subprocess.check_output(['git', '-C', str(root), *args])


def safe_path(name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and p.parts and '..' not in p.parts
            and p.as_posix() == name and '\\' not in name, f'unsafe path: {name}')
    return p


def regular(root, name):
    p = root.joinpath(*safe_path(name).parts)
    require(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(root)
            and p.resolve() == p, f'not a regular in-tree file: {name}')
    return p


def module_sources(names):
    result = {n for n in names if n == ROOT + '.lean' or
              n.startswith(ROOT + '/') and n.endswith('.lean')}
    require(ROOT + '.lean' in result, 'missing project root')
    return result


def source_tree(files):
    """Reconstruct Git tree SHA from regular-file mode and blob identities."""
    root = {}
    for name, row in files.items():
        parts = safe_path(name).parts
        require(row['mode'] in ('100644', '100755') and HEX40.fullmatch(row['blob']),
                f'unsupported source entry: {name}')
        d = root
        for part in parts[:-1]:
            d = d.setdefault(part, {})
            require(isinstance(d, dict), f'file-directory collision: {name}')
        require(parts[-1] not in d, f'duplicate path: {name}')
        d[parts[-1]] = (row['mode'], row['blob'])

    def walk(d):
        out = b''
        for name, value in sorted(d.items(), key=lambda item:
                                  item[0].encode() + (b'/' if isinstance(item[1], dict) else b'')):
            mode, sha = ('40000', walk(value)) if isinstance(value, dict) else value
            out += mode.encode() + b' ' + name.encode() + b'\0' + bytes.fromhex(sha)
        return git_hash('tree', out)
    return walk(root)


def tracked(root):
    result = {}
    for entry in git(root, 'ls-tree', '-r', '-z', 'HEAD').decode().split('\0'):
        if not entry:
            continue
        meta, name = entry.split('\t', 1)
        mode, kind, blob = meta.split()
        require(kind == 'blob' and mode in ('100644', '100755'), f'unsupported tree entry {name}')
        data = regular(root, name).read_bytes()
        require(git_hash('blob', data) == blob, f'checkout differs from HEAD: {name}')
        result[name] = {'mode': mode, 'blob': blob, 'sha256': digest(data)}
    return result


def local_modules(directory):
    return module_sources([ROOT + '.lean'] +
        [str(p.relative_to(directory)) for p in (directory / ROOT).rglob('*.lean') if p.is_file()])


def check_source(source, files, expected_tree):
    require(source_tree(files) == expected_tree, 'source Git tree mismatch')
    for name, row in files.items():
        data = regular(source, name).read_bytes()
        require(digest(data) == row['sha256'] and git_hash('blob', data) == row['blob'],
                f'source mismatch: {name}')
    require(local_modules(source) == module_sources(files), 'unexpected project module')


def artifacts_for(modules):
    return {f'lib/lean/{name[:-5]}{ext}' for name in modules for ext in SUFFIXES}


def pack(source, output):
    source = source.resolve(strict=True)
    files = tracked(source)
    tree = git(source, 'rev-parse', 'HEAD^{tree}').decode().strip()
    commit = git(source, 'rev-parse', 'HEAD').decode().strip()
    check_source(source, files, tree)
    modules = module_sources(files)
    build = (source / '.lake/build').resolve(strict=True)
    require(not output.exists(), 'output already exists')
    meta = {'version': 1, 'repository': 'shulda/lean_nsp', 'commit': commit,
            'tree': tree, 'files': files, 'artifacts': {}}
    require(all(pin in files for pin in (*PINS, 'tools/lakefile.offline.toml', *WORK_FILES)),
            'missing pinned source metadata')
    for name in sorted(artifacts_for(modules)):
        if not (build / name).exists():
            require(not name.endswith('.olean'), f'missing compiled module: {name}')
            continue
        p = regular(build, name)
        meta['artifacts'][name] = {'bytes': p.stat().st_size, 'sha256': sha_file(p)}
    require(sum(v['bytes'] for v in meta['artifacts'].values()) <= MAX_BYTES, 'snapshot too large')
    output.parent.mkdir(parents=True, exist_ok=True)
    try:
        with zipfile.ZipFile(output, 'x', compression=zipfile.ZIP_DEFLATED, compresslevel=3) as z:
            z.writestr('manifest.json', json.dumps(meta, sort_keys=True, indent=2) + '\n')
            for name in meta['artifacts']:
                z.write(build / name, name)
        require(output.stat().st_size <= MAX_ZIP, 'compressed snapshot exceeds transfer limit')
    except BaseException:
        output.unlink(missing_ok=True)
        raise
    print(f'PROJECT_OLEANS_PACKED {commit} {tree} modules={len(modules)} bytes={output.stat().st_size}')


def restore(archive, source, workspace, bundle, expected_tree, expected_sha):
    """Validate complete archive and exact source tree before copying any file."""
    source, workspace, bundle = (p.resolve(strict=True) for p in (source, workspace, bundle))
    require(workspace != source and workspace != bundle and not workspace.is_relative_to(bundle),
            'workspace must be separate from source and bundle')
    require(HEX40.fullmatch(expected_tree) and HEX64.fullmatch(expected_sha), 'invalid expected hash')
    require(archive.stat().st_size <= MAX_ZIP and sha_file(archive) == expected_sha, 'archive hash/size mismatch')
    dest = workspace / '.lake/build/lib/lean'
    require(not dest.exists() or dest.is_dir() and not any(dest.iterdir()), 'refusing nonempty compiled workspace')
    require(dest.resolve() == dest, 'symlinked destination')
    with zipfile.ZipFile(archive) as z:
        info = z.infolist()
        names = [e.filename for e in info]
        require(len(names) == len(set(names)) and 'manifest.json' in names, 'duplicate or missing archive entry')
        require(sum(e.file_size for e in info) <= MAX_BYTES + 4*1024**2, 'oversize archive')
        for e in info:
            safe_path(e.filename)
            require(not e.is_dir() and stat.S_IFMT(e.external_attr >> 16) in (0, stat.S_IFREG),
                    f'unsupported archive entry {e.filename}')
        require(z.getinfo('manifest.json').file_size < 4*1024**2, 'manifest too large')
        m = json.loads(z.read('manifest.json'))
        require(m['version'] == 1 and m['repository'] == 'shulda/lean_nsp'
                and HEX40.fullmatch(m['commit']) and m['tree'] == expected_tree, 'wrong snapshot identity')
        files = m['files']
        check_source(source, files, expected_tree)
        modules = module_sources(files)
        actual = local_modules(workspace)
        require(actual == modules, 'workspace modules differ from snapshot')
        for name in modules | set(WORK_FILES):
            require(sha_file(regular(workspace, name)) == files[name]['sha256'], f'workspace source mismatch: {name}')
        require(sha_file(regular(workspace, 'lakefile.toml')) == files['tools/lakefile.offline.toml']['sha256'],
                'offline workspace configuration mismatch')
        for pin in PINS:
            require(sha_file(regular(bundle, 'meta/' + Path(pin).name)) == files[pin]['sha256'],
                    f'offline bundle pin mismatch: {pin}')
        lean = regular(bundle, 'lean/bin/lean')
        lock = json.loads(regular(source, 'tools/toolchain-lock.json').read_text())
        require(f'commit {lock["lean_commit"]}' in subprocess.check_output([lean, '--version'], text=True),
                'wrong Lean executable')
        a = m['artifacts']
        require(set(names) == set(a) | {'manifest.json'} and set(a) <= artifacts_for(modules),
                'unexpected or missing compiled artifact')
        require({f'lib/lean/{n[:-5]}.olean' for n in modules} <= set(a), 'missing project olean')
        # Stage privately next to destination; never extract a zip directly into workspace.
        dest.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix='.project-oleans-', dir=dest.parent) as tmp:
            stage = Path(tmp) / 'lean'
            stage.mkdir()
            for name, row in a.items():
                require(z.getinfo(name).file_size == row['bytes'] and HEX64.fullmatch(row['sha256']),
                        f'invalid compiled metadata: {name}')
                p = stage.joinpath(*safe_path(name).parts[2:])
                p.parent.mkdir(parents=True, exist_ok=True)
                with z.open(name) as src, p.open('xb') as dst:
                    shutil.copyfileobj(src, dst, length=1024**2)
                require(sha_file(p) == row['sha256'], f'compiled checksum mismatch: {name}')
            if dest.exists():
                dest.rmdir()  # fails if another process filled the directory
            stage.rename(dest)
    print(f'PROJECT_OLEANS_RESTORED {m["commit"]} {expected_tree} modules={len(modules)}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    p = sub.add_parser('pack')
    p.add_argument('source', type=Path)
    p.add_argument('archive', type=Path)
    r = sub.add_parser('restore')
    for arg in ('archive', 'source', 'workspace', 'bundle'):
        r.add_argument(arg, type=Path)
    r.add_argument('--tree', required=True)
    r.add_argument('--sha256', required=True)
    args = parser.parse_args()
    if args.command == 'pack':
        pack(args.source, args.archive)
    else:
        restore(args.archive, args.source, args.workspace, args.bundle, args.tree, args.sha256)


if __name__ == '__main__':
    main()
