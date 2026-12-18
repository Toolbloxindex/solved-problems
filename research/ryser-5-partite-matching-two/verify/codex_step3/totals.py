from pathlib import Path
import sys

directory = Path(__file__).resolve().parent
seen = {}
for name in sys.argv[1:]:
    for row in Path(name).read_text().splitlines():
        if row.startswith("catalog "):
            continue
        tag,k,i,s,d,e,r,h,c,l = row.split()
        assert tag == "verified" and int(i) not in seen
        seen[int(i)] = tuple(map(int,(k,s,d,e,r,h,c,l)))
assert set(seen)==set(range(1,311))
print("Step 3 exact query replay")
print("round removed left single pair empty_pair pair_replies height")
left = 310
for k in range(1,10):
    cases = [line.split() for line in directory.joinpath(f"round{k}.cert").read_text().splitlines()]
    ids = [int(a[0]) for a in cases]
    assert len(ids)==len(set(ids))
    assert set(ids)=={i for i in seen if seen[i][0]==k}
    for line in cases:
        _,s,d,*rest=seen[int(line[0])]
        assert s+d==len(line)-1
    stats=[sum(seen[i][p] for i in ids) for p in (1,2,3,4)]
    left-=len(ids)
    print(k,len(ids),left,*stats,max(seen[i][5] for i in ids))
tot = list(map(sum,zip(*seen.values())))
print("Total queries",tot[1]+tot[2],"single",tot[1],"pair",tot[2],"nonempty pair",tot[2]-tot[3],"pair replies",tot[4])
print("Single queries containing an entire added row",tot[7])
print("Positive key tests retained despite no exact isomorphism, counting cache misses",tot[6])
assert left == 0
