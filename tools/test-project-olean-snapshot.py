#!/usr/bin/env python3
"""Exercise real Lean import, strict incremental compilation and failure cases."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import tempfile
import zipfile

spec = importlib.util.spec_from_file_location('snapshot', Path(__file__).with_name('project-olean-snapshot.py'))
s = importlib.util.module_from_spec(spec)
spec.loader.exec_module(s)


def run(cmd, cwd=None, env=None, ok=True):
    p = sp.run(cmd, cwd=cwd, env=env, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    if (p.returncode == 0) != ok:
        raise RuntimeError(f'{cmd} returned {p.returncode}:\n{p.stdout}')
    return p.stdout


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(data)


def rejects(f, name):
    try:
        f()
    except (ValueError, KeyError, zipfile.BadZipFile, OSError):
        print('REJECTED', name)
    else:
        raise RuntimeError(f'accepted {name}')


def test(lean):
    version = run([lean, '--version'])
    import re
    commit = re.search(r'commit ([0-9a-f]{40})', version).group(1)
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        src = tmp/'source'
        src.mkdir()
        write(src/'NspFormalization/Basic.lean', 'theorem cached : 2 + 2 = 4 := rfl\n')
        write(src/'NspFormalization.lean', 'import NspFormalization.Basic\n')
        for name in s.WORK_FILES:
            write(src/name, '\n')
        write(src/'lake-manifest.json', '{}\n')
        write(src/'tools/toolchain-lock.json', json.dumps({'lean_commit': commit}))
        write(src/'tools/lakefile.offline.toml', 'name = "snapshot_test"\n')
        write(src/'lakefile.toml', 'name = "snapshot_test"\n')
        write(src/'.gitignore', '.lake/\n')
        run(['git','init','-q'], src)
        run(['git','add','.'], src)
        run(['git','-c','user.name=CI','-c','user.email=ci@example.invalid','commit','-qm','fixture'], src)
        tree = run(['git','rev-parse','HEAD^{tree}'], src).strip()
        build = src/'.lake/build/lib/lean'
        build.mkdir(parents=True)
        env = dict(os.environ, LEAN_PATH=str(build))
        for name in ('NspFormalization/Basic', 'NspFormalization'):
            out = build/(name+'.olean')
            out.parent.mkdir(parents=True, exist_ok=True)
            run([lean,'-DautoImplicit=false','-DwarningAsError=true','-j1','-o',str(out),name+'.lean'], src, env)
        archive = tmp/'project.zip'
        s.pack(src, archive)
        sha = s.sha_file(archive)
        # A small synthetic bundle for testing; use the actual pinned Lean executable.
        bundle = tmp/'bundle'
        for pin in s.PINS:
            p = bundle/'meta'/Path(pin).name
            p.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src/pin,p)
        import shlex
        p = bundle/'lean/bin/lean'
        write(p, '#!/bin/sh\nexec '+shlex.quote(lean)+' "$@"\n')
        p.chmod(0o755)

        def workspace(name):
            w = tmp/name
            w.mkdir()
            for f in s.local_modules(src) | set(s.WORK_FILES):
                (w/f).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src/f,w/f)
            shutil.copyfile(src/'tools/lakefile.offline.toml',w/'lakefile.toml')
            return w

        w = workspace('ok')
        s.restore(archive,src,w,bundle,tree,sha)
        lib = w/'.lake/build/lib/lean'
        check_env = dict(os.environ, LEAN_PATH=str(lib))
        write(w/'Check.lean','import NspFormalization\n#check cached\n#print axioms cached\n')
        output = run([lean,'-DautoImplicit=false','-DwarningAsError=true','Check.lean'],w,check_env)
        assert 'cached' in output
        write(w/'NspFormalization/Increment.lean','import NspFormalization.Basic\ntheorem incremental : 2 + 2 = 4 := cached\n')
        run([lean,'-DautoImplicit=false','-DwarningAsError=true','-o',str(lib/'NspFormalization/Increment.olean'),'NspFormalization/Increment.lean'],w,check_env)
        write(w/'Check.lean','import NspFormalization.Increment\n#print axioms incremental\nexample : False := by trivial\n')
        run([lean,'-DautoImplicit=false','-DwarningAsError=true','Check.lean'],w,check_env,ok=False)
        rejects(lambda:s.restore(archive,src,w,bundle,tree,sha),'nonempty cache')
        rejects(lambda:s.restore(archive,src,workspace('wrongtree'),bundle,'0'*40,sha),'wrong tree')
        rejects(lambda:s.restore(archive,src,workspace('badsha'),bundle,tree,'0'*64),'wrong archive checksum')
        w = workspace('edited')
        write(w/'NspFormalization/Basic.lean','theorem cached : False := by trivial\n')
        rejects(lambda:s.restore(archive,src,w,bundle,tree,sha),'edited source module')
        w = workspace('newmodule')
        write(w/'NspFormalization/Untracked.lean','example : True := trivial\n')
        rejects(lambda:s.restore(archive,src,w,bundle,tree,sha),'unexpected module')
        pin = bundle/'meta/lake-manifest.json'
        data = pin.read_bytes()
        pin.write_text('{"wrong":true}')
        rejects(lambda:s.restore(archive,src,workspace('badpin'),bundle,tree,sha),'wrong dependency manifest')
        pin.write_bytes(data)
        # Recompute the outer hash: per-file integrity and path allowlist must still reject.
        with zipfile.ZipFile(archive) as z, zipfile.ZipFile(tmp/'tampered.zip','w') as dst:
            for name in z.namelist():
                b = z.read(name)
                if name.endswith('Basic.olean'):
                    b = bytes([b[0]^1])+b[1:]
                dst.writestr(name,b)
        bad = tmp/'tampered.zip'
        rejects(lambda:s.restore(bad,src,workspace('tampered'),bundle,tree,s.sha_file(bad)),'changed compiled bytes')
        with zipfile.ZipFile(archive) as z, zipfile.ZipFile(tmp/'traversal.zip','w') as dst:
            for name in z.namelist():
                dst.writestr(name,z.read(name))
            dst.writestr('../outside','no')
        bad = tmp/'traversal.zip'
        rejects(lambda:s.restore(bad,src,workspace('traversal'),bundle,tree,s.sha_file(bad)),'path traversal')
        print('PROJECT_OLEANS_TEST_OK: imported cached theorem, compiled incremental module, rejected invalid proof and malformed archives')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean', default=shutil.which('lean'), required=False)
    a = p.parse_args()
    if not a.lean:
        p.error('provide --lean')
    test(str(Path(a.lean).resolve(strict=True)))
