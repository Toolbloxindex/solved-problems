"""Install only named pinned public wheels into a local unpack dir; no system changes."""
from pathlib import Path
from json import loads
from hashlib import sha256
from urllib.request import urlopen
from zipfile import ZipFile
from io import BytesIO

p = Path(__file__).resolve().parent
for name in ('six','numpy','scipy','python-sat'):
    j=loads((p/f'{name}-pypi.download').read_text())
    urls=[x for x in j['urls'] if ('cp314-cp314-manylinux' in x['filename'] and 'x86_64' in x['filename']) or 'none-any.whl' in x['filename']]
    assert len(urls)==1
    u=urls[0]; assert u['url'].startswith('https://files.pythonhosted.org/')
    with urlopen(u['url'],timeout=20) as f: data=f.read()
    assert sha256(data).hexdigest()==u['digests']['sha256']
    print(u['filename'],u['digests']['sha256'],flush=True)
    with ZipFile(BytesIO(data)) as whl: whl.extractall(p/'libs')
