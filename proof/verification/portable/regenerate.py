"""Rebuild a leaf setup file from fresh Mathlib artifacts under Lean 4.37.0.
Usage: python3 regenerate.py MODULE /abs/mathlib/.lake/build/lib/lean /abs/fresh/MODULE.json
This never copies an old path and never rebuilds any Lean source.
"""
from pathlib import Path
import json,sys,re,hashlib
name,base,out=sys.argv[1:]
assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*',name)
root=Path(base).absolute()
assert root.is_dir()
dest=Path(out).absolute()
assert not dest.exists()
lst=Path(__file__).with_name('r23-module-names.txt')
ns=lst.read_text().splitlines()
assert len(ns)==len(set(ns))==6114
arts={}
for n in ns:
 assert n.startswith('Mathlib.') and '/' not in n
 p=str(root.joinpath(*n.split('.')))
 ol=[p+s for s in ('.olean','.olean.server','.olean.private')]
 ir=[p+'.ir.sig']
 for k in ol+ir:
  if not Path(k).is_file():raise SystemExit('Missing artifact '+k)
 arts[n]=[ol,ir]
config=dict(name=name,isModule=False,options={},plugins=[],dynlibs=[],importArts=arts)
with dest.open('x') as f:json.dump(config,f,indent=1,sort_keys=True);f.write('\n')
print(name,len(arts),hashlib.sha256(dest.read_bytes()).hexdigest())

