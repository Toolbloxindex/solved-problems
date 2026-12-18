from pathlib import Path

def read(name):
    return Path(name).read_text().splitlines()

assert [i for i, t in enumerate(read("probe6.txt")) if t == "?"] == [171]
for k in (4, 5, 6):
    pool = read(f"pool{k}.txt")
    ids = [i for i, t in enumerate(read(f"probe{k}.txt")) if t == "?"]
    assert [int(r.split()[0]) for r in pool] == ids
    for line in pool:
        h = line.split()[1:k+1]
        assert len(h) == k and all(len(w) == 5 and w.isdigit() for w in h)
        for c in zip(*h):
            assert sorted(set(map(int,c))) == list(range(len(set(c))))
for name,n in (("roots",9),("tenreps",10),("final.list",9),("remaining.list",9)):
    for line in read(name):
        h = line.split()
        assert len(h)==n and all(len(w)==3 and w.isdigit() for w in h)
        assert line == " ".join(h) + (" " if n==9 else "")
        for i,c in enumerate(zip(*h)):
            assert sorted(set(map(int,c)))==list(range(1,len(set(c))+1))
            if n==10 and i==2:
                assert len(set(c))<8
exception = "111 111 122 123 134 245 256 267 278 "
before = read("final.list")
assert before.count(exception)==1 and len(before)==311
assert [r for r in before if r!=exception] == read("remaining.list")
h = exception.split()[1:]
assert len(set(w[2] for w in h))==8
label = {"1":"0","2":"1"}
leaf = dict(zip("4567132","0123456"))
assert sorted(label[x]+leaf[y] for x,y,z in h)==sorted("10 11 12 13 04 05 06 06".split())
print("Checked the six-row seed index, contiguous alphabets and the exceptional triple projection")
