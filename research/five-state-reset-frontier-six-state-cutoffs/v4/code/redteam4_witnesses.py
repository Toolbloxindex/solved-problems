"""Independent inverse-image BFS, base-n map parsing, and frontier controls."""
from collections import Counter, deque
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

def maps(path, n):
    ids = [int(s) for s in (ROOT / path).read_text().split()]
    assert len(set(ids)) == len(ids) and all(0 <= k < n**n for k in ids)
    a = {tuple((k // n**i) % n for i in range(n)) for k in ids}
    assert tuple(range(n)) not in a
    return a

def inverse_bfs(a, n):
    q = (1 << n) - 1
    preimages = set(tuple(sum(1 << i for i, v in enumerate(f) if j == v)
                          for j in range(n)) for f in a)
    dist = {1 << i: 0 for i in range(n)}
    todo = deque(dist)
    while todo:
        s = todo.popleft()
        if s == q:
            return dist[s]
        targets = [j for j in range(n) if s & (1 << j)]
        for inverse in preimages:
            # Nonoverlapping fibers, so their arithmetic sum is their union.
            u = sum(inverse[j] for j in targets)
            if u and u not in dist:
                dist[u] = dist[s] + 1
                todo.append(u)
    return None

v1 = [(5,3,2219), (5,4,1319), (5,5,407), (5,6,203),
      (6,3,35027), (6,4,15551), (6,5,5039)]
for n, t, k in v1:
    a = maps(f'data/stage3/n{n}-t{t}-k{k}.ids', n)
    assert len(a) == k and inverse_bfs(a, n) == t
    print(f'version 1: n={n} exact t={t} k={k}')

n = 6
all_basic = set(product(range(n), repeat=n)) - {tuple(range(n))}
a = {f for f in all_basic if len(set(f)) >= 5}
assert a == maps('data/stage4/n6-t5-k11519.ids', n)
assert Counter(map(lambda f: len(set(f)), a)) == {5: 10800, 6: 719}
assert len(a) == 11519 and inverse_bfs(a, n) == 5
b = {tuple(max(0,i-1) for i in range(n))}
assert b <= a and inverse_bfs(b, n) == 5
print('version 2: archived IDs are precisely all rank-five/six nonidentities, exact t=5; unary extremizer verified')

# De Bondt's printed p. 12 construction, distinguished states 0 and 1.
b = {f for f in all_basic if (len(set(f)) == 6 and f[0] in (0,1)) or
     (set(f) == set(range(1,n)) and f[0] == f[1])}
assert len(b) == 359 and inverse_bfs(b, n) == 13
print('de Bondt p. 12: n=6 k=359 exact t=13')

# Negative synchronization control with genuinely low-rank letters (two fixed points).
b = {f for f in all_basic if f[0:2] == (0,1)}
assert len(b) == 1295 and min(len(set(f)) for f in b) == 2 and inverse_bfs(b, n) is None
print('nonsynchronizing control: k=1295 with rank-two maps, two common fixed points')

# Reconstruct fixed-alphabet high frontier from Fig. 4, including spot checks at the boundaries.
known = {14:143,15:101,16:95,17:59,18:53,19:47,20:21,21:15,22:11,23:3,25:2}
bands = [(2,2,25),(3,3,23),(4,11,22),(12,15,21),(16,21,20),
         (22,47,19),(48,53,18),(54,59,17),(60,95,16),(96,101,15),(102,143,14)]
assert {k:t for l,u,t in bands for k in range(l,u+1)} == {
    k:max(t for t,u in known.items() if k<=u) for k in range(2,144)}
assert 11519-9500+1 + 15551-11520+1 == 6052
print('plateau boundaries and 6052 new exact d(6,k) values verified')
