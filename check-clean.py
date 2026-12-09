#!/usr/bin/env python3
"""Check current Lean modules from scratch, or incrementally from the frozen v1 pair."""
import argparse
import concurrent.futures
import graphlib
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tarfile
import zipfile

project = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--toolchain-root', type=Path, default=project.parent/'toolchain'/'lean-4.30.0-linux')
parser.add_argument('--packages', type=Path, default=project.parent/'mathlib-bootstrap'/'.lake'/'packages')
parser.add_argument('--jobs', type=int, default=1)
parser.add_argument('--save-build', type=Path, help='copy verified project objects to a new directory after PASS')
parser.add_argument('--baseline-source', type=Path, help='immutable v1 source ZIP (optional)')
parser.add_argument('--baseline-cache', type=Path, help='immutable v1 Linux cache (optional)')
args = parser.parse_args()
if (args.baseline_source is None) != (args.baseline_cache is None):
    parser.error('both baseline files are required for selective replay')
if args.save_build is not None and args.save_build.exists():
    parser.error("--save-build must name a directory that does not exist")
if args.jobs < 1:
    parser.error('--jobs must be positive')
packages = args.packages.resolve()
lean = args.toolchain_root.resolve()/'bin'/'lean'
pin = 'c5ea00351c28e24afc9f0f84379aa41082b1188f'
found = subprocess.check_output(['git','-C', str(packages/'mathlib'), 'rev-parse','HEAD'],text=True).strip()
if found != pin:
    raise SystemExit(f'mathlib pin mismatch: {found}')
print(subprocess.check_output([lean,'--version'],text=True).strip(),flush=True)
sources = {'.'.join(p.relative_to(project/'work').with_suffix('').parts):p for p in sorted((project/'work').rglob('*.lean'))}
imports = {}
for name, path in sources.items():
    src = path.read_text()
    if re.search(r'(?m)^\s*(?:axiom|unsafe\s+(?:def|theorem))\b|\b(?:sorry|admit|native_decide)\b', re.sub(r'--[^\n]*|/\-.*?\-/', '', src, flags=re.S)):
        raise SystemExit(f'Forbidden proof escape or declaration in {path.name}')
    imports[name] = {x for x in re.findall(r'(?m)^\s*(?:public\s+)?import\s+(\S+)',src) if x in sources}
sha = lambda b: hashlib.sha256(b).hexdigest()
def object_name(name):
    return name.replace('.', '/') + '.olean'

changed, affected, reused = set(sources), set(sources), {}
if args.baseline_source is not None:
    expected_v1 = [
        (args.baseline_source, 'dd83c8b1346d790dee8beceb6a398e2d4ea47a6f25b65f35d322bf756f7fdda2'),
        (args.baseline_cache, 'fdb3c2844818dcd3724bf8ee1e1fc21ee375654294fa2901f0cd9b52915d966b'),
    ]
    for path, digest in expected_v1:
        if sha(path.read_bytes()) != digest:
            raise SystemExit(f'Baseline SHA-256 mismatch: {path}')
        print(f'BASELINE {path.name} sha256={digest}', flush=True)
    with zipfile.ZipFile(args.baseline_source) as source_zip:
        old = {'.'.join(Path(n).relative_to('work').with_suffix('').parts): source_zip.read(n)
            for n in source_zip.namelist() if n.startswith('work/') and n.endswith('.lean')}
    if set(old) - set(sources):
        raise SystemExit('Unexpected deleted v1 module')
    changed = {name for name, path in sources.items() if old.get(name) != path.read_bytes()}
    affected = changed.copy()
    while True:
        next_affected = affected | {n for n, deps in imports.items() if deps & affected}
        if next_affected == affected:
            break
        affected = next_affected
    print('CHANGED ' + ' '.join(sorted(changed)), flush=True)
    print('AFFECTED ' + ' '.join(sorted(affected)), flush=True)
    with tarfile.open(args.baseline_cache, 'r:gz') as t:
        digests = dict(reversed(line.split('  ', 1))
            for line in t.extractfile('MODULES.sha256').read().decode().splitlines() if line)
        if set(digests) != {object_name(name) for name in old}:
            raise SystemExit('v1 cache module inventory differs from v1 source')
        for name in sorted(set(sources) - affected):
            obj = object_name(name)
            data = t.extractfile(obj).read()
            if sha(data) != digests[obj]:
                raise SystemExit(f'Baseline object SHA-256 mismatch: {obj}')
            reused[name] = data

g = graphlib.TopologicalSorter()
for name in sorted(affected):
    g.add(name, *sorted(imports[name] & affected))
with tempfile.TemporaryDirectory(prefix='erdos197-check-') as out:
    for name, data in reused.items():
        dest = Path(out) / object_name(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        print(f'REUSE {name} sha256={sha(data)}', flush=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([out]+[str(p/'.lake'/'build'/'lib'/'lean') for p in sorted(packages.iterdir()) if p.is_dir()]))
    def check(name):
        (Path(out) / name.replace(".", "/")).parent.mkdir(parents=True, exist_ok=True)
        heartbeats = ['-DmaxHeartbeats=2000000'] if name == 'Erdos197Interval.Basic' else []
        r = subprocess.run([lean,'--trust=0','-DwarningAsError=true','-DautoImplicit=false','-j1','-M5800', *heartbeats,
                            '-o',str(Path(out)/(name.replace('.','/')+'.olean')),str(sources[name].relative_to(project))],
                           env=env,cwd=project,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        return r.returncode,r.stdout
    g.prepare()
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        active = {}
        while g.is_active():
            for name in g.get_ready():
                active[pool.submit(check,name)] = name
            done,_ = concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
            for f in sorted(done,key=lambda x:active[x]):
                name = active.pop(f)
                rc,lines = f.result()
                print(f'CHECK {name} exit={rc}',flush=True)
                if lines:
                    print(lines,end='',flush=True)
                if rc:
                    raise SystemExit(f'FAIL {name} exit={rc}')
                for ax in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',lines,re.S):
                    if set(t.strip() for t in ax.split(',') if t.strip()) - {'propext','Classical.choice','Quot.sound'}:
                        raise SystemExit(f'Forbidden axiom in {name}: {ax}')
                g.done(name)
    for name, data in reused.items():
        if (Path(out) / object_name(name)).read_bytes() != data:
            raise SystemExit(f'Unexpected change to reused object: {name}')
    print(f'REPLAY built={len(affected)} reused={len(reused)}', flush=True)
    if args.save_build is not None:
        shutil.copytree(out, args.save_build)
print(f'PASS exit=0 modules={len(sources)}')
