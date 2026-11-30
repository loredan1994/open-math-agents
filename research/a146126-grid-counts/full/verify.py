"""Replay all six widths from sources with the pinned Lake environment on PATH."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
repo=here.parents[2]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--jobs',type=int,default=2)
args=parser.parse_args()
expected={line.split()[1]:line.split()[0] for line in (here/'parent.sha256').read_text().splitlines()}
sources={'.'.join(p.relative_to(here/'src').with_suffix('').parts):p for p in (here/'src').rglob('*.lean')}
for module,relative in [('OMAStatements.S_oeis_a146126','statements/oeis-a146126.lean'),
                        ('OMAReductions.R_oeis_a146126_R1','reductions/oeis-a146126.R1.lean')]:
    path=repo/relative
    assert sha256(path.read_bytes()).hexdigest()==expected[relative],f'Unexpected source hash: {relative}'
    sources[module]=path
version=subprocess.check_output(['lean','--version'],text=True)
assert re.search(r'\bversion 4\.33\.1\b',version),version
dependencies={}
for name,p in sources.items():
    imports={dep for line in re.findall(r'^import[ \t]+([^\n]+)',p.read_text(),re.M) for dep in line.split()}
    dependencies[name]=imports.intersection(sources)
    for dep in imports.difference(sources):
        assert dep=='Mathlib' or dep.startswith(('Mathlib.','Batteries.','Lean.','Std.','Init.')),dep
with TemporaryDirectory(prefix='a146126-lean-') as tmp:
    root=Path(tmp)
    env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+os.environ.get('LEAN_PATH',''))
    for name,p in sources.items():
        rel=Path(*name.split('.')).with_suffix('.lean')
        (root/rel).parent.mkdir(parents=True,exist_ok=True)
        (root/rel).write_bytes(p.read_bytes())
    def check(name):
        src=Path(*name.split('.')).with_suffix('.lean')
        print(f'Checking {name}',flush=True)
        run=subprocess.run(['lean','-j2','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3',
                            '-o',str(src.with_suffix('.olean')),str(src)],cwd=root,env=env,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if run.returncode:
            raise RuntimeError(f'{name} failed\n{run.stdout[-8000:]}')
        if name=='FullSix':
            needle="'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
            assert needle in run.stdout,run.stdout[-2000:]
            print(needle,flush=True)
        elif name.startswith(('OMAReductions.','OMAStatements.')):
            print(f'Compiled registered source {name}',flush=True)
    active={}
    done=set()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while len(done)<len(sources):
            for name in sorted(sources.keys()-done-set(active.values())):
                if len(active)>=args.jobs: break
                if dependencies[name]<=done: active[pool.submit(check,name)]=name
            if not active: raise ValueError('Cyclic module imports')
            completed,_=wait(active,return_when=FIRST_COMPLETED)
            for future in completed:
                name=active.pop(future)
                future.result()
                done.add(name)
            if len(done)%20==0: print(f'{len(done)} of {len(sources)} modules compiled',flush=True)
