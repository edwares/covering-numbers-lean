"""Run with lake env python3 ../replay.py from lean/ after fetching Mathlib."""
import os, pathlib, subprocess, tempfile, re, graphlib
from pathlib import Path
root=Path(__file__).resolve().parent
os.chdir(root/'lean')
def run(*args):
    print('lean',*args,flush=True)
    subprocess.run(['lean',*args],check=True)
run('--version')
files={'.'.join(p.with_suffix('').parts):p for p in Path('LeapsInBounds').rglob('*.lean')}
assert len(files)==28
deps={n:re.findall(r'^(?:public )?import (LeapsInBounds[.\w]+)',p.read_text(),re.M) for n,p in files.items()}
with tempfile.TemporaryDirectory() as d:
    os.environ['LEAN_PATH']=d+os.pathsep+os.environ['LEAN_PATH']
    for n in graphlib.TopologicalSorter(deps).static_order():
        p=files[n]
        out=Path(d)/p.with_suffix('.olean')
        out.parent.mkdir(parents=True,exist_ok=True)
        run('-j3','-s','131072','-o',str(out),str(p))
    run('-j2','BranchChecks.lean')
    os.chdir(root/'checks')
    run('-j2','-o',d+'/Expected.olean','Expected.lean')
    run('-j2','-s','131072','--run','Compare.lean')
    run('-j1','-s','131072','--run','Recheck.lean')
