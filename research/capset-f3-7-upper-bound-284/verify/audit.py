"""Feed the certificate to the alternative C++ enumeration and compare margins."""
from subprocess import run
from verify_upper_bound import CERT, profiles

lines = []
for t, spec in CERT.items():
    if type(spec) is tuple:
        w, z, values = spec
        lines.append(' '.join(map(str, (*t, len(values), *w, *z))))
        for (u, v, _), g in zip(profiles(111, 45), values):
            lines.append(f'{u} {v} {g}')
    else:
        lines.append(' '.join(map(str, (*t, 0, *spec))))
data = run(['./audit'], input='\n'.join(lines)+'\n', text=True, stdout=-1, check=True)
with open('upper.log') as stream:
    expected = [line.split() for line in stream if line.startswith('Excluded (')]
assert len(expected) == len(data.stdout.splitlines()) == len(CERT)
for line in data.stdout.splitlines():
    a, b, c, count, margin = map(int, line.split())
    key = str((a, b, c)).split()
    row, = [e for e in expected if e[1:4] == key]
    assert int(row[-1]) == margin > 0 and count >= int(row[-3])
    print(line)
print('All margins agree')
