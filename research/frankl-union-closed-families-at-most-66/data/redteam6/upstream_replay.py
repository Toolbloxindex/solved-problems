#!/usr/bin/env python3
"""Check all eight archives against DOI metadata, extract only proof-related files."""
from hashlib import file_digest
from pathlib import Path
from zipfile import ZipFile
from json import loads
import shutil

p=Path(__file__).resolve().parent
for x in loads((p/'peng-live.download').read_text())['files']:
    if not x['key'].endswith('.zip'): continue
    i=int(x['key'].split('part')[1][0])
    source=(p.parent/'stage3'/f'peng-part{i}.download' if i<=2 else p/f'part{i}.download')
    with source.open('rb') as f: assert 'md5:'+file_digest(f,'md5').hexdigest()==x['checksum']
    print(source.name, 'MD5 matches DOI', flush=True)
    with ZipFile(source) as zip:
        for n in zip.namelist():
            dest=Path(n)
            assert len(dest.parts) in (2,3) and '..' not in dest.parts
            assert dest.parts[0]=='union-closed-62'
            if len(dest.parts)==3 and dest.parts[1] in {'certs','runs','checkers','crosscheck','src'}:
                if dest.suffix not in {'.cnf','.blrat','.py','.cpp','.json'}: continue
            elif n not in {'union-closed-62/verify_all.py','union-closed-62/expected-output.json'}:
                continue
            target=p/'upstream'/dest
            target.parent.mkdir(parents=True,exist_ok=True)
            with zip.open(n) as src,target.open('wb') as out: shutil.copyfileobj(src,out)
r=p/'upstream/union-closed-62'
assert {x.stem for x in (r/'runs').glob('*.cnf')} == {x.stem for x in (r/'certs').glob('*.blrat')}
assert len(list((r/'certs').glob('*.blrat')))==77
