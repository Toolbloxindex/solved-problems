"""Replay exact base certificates and challenge the uniform schedule in literal triples."""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement, pairwise
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def box(width):
    return set(combinations_with_replacement(range(width + 1), 3))


def step(p, q):
    return sorted(b - a for a, b in zip(p, q, strict=True)) == [0, 0, 1]


def check_cover(paths, points, length):
    require(all(len(path) == length for path in paths), 'wrong ribbon length')
    require(Counter(p for path in paths for p in path) == Counter(points), 'wrong vertex multiset')
    require(all(step(p, q) for path in paths for p, q in pairwise(path)), 'nonunit move')


def reflect(n, p):
    return tuple(n - a for a in reversed(p))


def endpoints(paths):
    return {p[0] for p in paths}, {p[-1] for p in paths}


def prescribed(n, points):
    ranks = Counter(map(sum, points))
    face = defaultdict(list)
    for p in points:
        if p[0] == 0:
            face[sum(p)].append(p)
    starts, counts = set(), Counter()
    active = 0
    for r in range(3*n + 1):
        active -= counts[r-n-3]
        needed = ranks[r] - active
        require(0 <= needed <= len(face[r]), 'invalid rank coefficient')
        counts[r] = needed
        active += needed
        starts.update(sorted(face[r], reverse=True)[:needed])
    return starts, {reflect(n, p) for p in starts}


def replace_start(starts, old, new):
    require(old in starts and new not in starts, 'invalid proposed start swap')
    return (starts - {old}) | {new}


def read_paths(packed):
    paths = []
    for point, word in packed:
        path = [tuple(point)]
        for axis in word:
            i = 'xyz'.index(axis)
            path.append(tuple(a + (j == i) for j, a in enumerate(path[-1])))
        paths.append(path)
    return paths


def extend(paths, amount):
    lifted = []
    for path in paths:
        require(path[0][0] == 0, 'old path does not start on the lower face')
        middle = [tuple(a + amount for a in p) for p in path]
        _, y, z = middle[0]
        head = [(x, y, z) for x in range(amount)]
        x, y, z = middle[-1]
        tail = [(x, y, z + h) for h in range(1, amount + 1)]
        lifted.append(head + middle + tail)
    return lifted


def expected_two_layer(n, full):
    m = n - 4
    old_starts, old_ends = prescribed(m, box(m))
    if n > 14:
        old_starts = replace_start(old_starts, (0, m-2, m-2), (0, m-3, m-1))
    low = {(d, y+2, z+2) for _, y, z in old_starts for d in (0, 1)}
    high = {(x+2, y+2, n-d) for x, y, _ in old_ends for d in (0, 1)}
    shell = {p for p in full if p[0] < 2 or p[2] > n-2} - low - high
    s, e = prescribed(n, full)
    s = replace_start(s, (0, n-1, n-1), (0, n-2, n))
    inherited_start, inherited_end = {p for p in low if p[0] == 0}, {p for p in high if p[2] == n}
    require(inherited_start <= s and inherited_end <= e, 'stretched endpoint leaves the target set')
    return shell, s - inherited_start, e - inherited_end


def one_layer(n, old):
    paths = extend(old, 1)
    for i in range((2*n+1)//3):
        path = []
        for r in range(3*i, 3*i+n+3):
            delta = (max(0, (r+2-n)//3) if r <= 2*n-2
                     else min(n, r//2) - ((2*n+1)//3 - 1))
            y = i + delta
            w = r-y
            path.append((max(0,w-n), y, min(w,n)))
        if 3*i == 2*n-5:
            require(path[1] == (0,n-3,n-1), 'unexpected one-layer square')
            path[1] = (0,n-2,n-2)
        paths.append(path)
    return paths


def latest_face(a):
    w = a-2
    for i in range((a-1)//2):
        path = []
        for r in range(2*i, 2*i+a):
            x = i + max(0,(r+1-w)//2)
            path.append((x,r-x,w))
        yield path


def label_switches(n, r):
    """Return birth labels crossing outward and inward on this transition."""
    k = (n-2)//3
    if r < n:
        return None, r if r%3 == 2 else None
    if r == n:
        return None, 6
    if r >= 2*n+1:
        reverse_source = 3*n-r-1
        return (2*n-2-reverse_source if reverse_source%3 == 2 else None), None
    if r >= 2*n-11:
        a, b = 2*n, n
        return {
            -11:(3*(k-4)+2,b+3*(k-4)+1), -10:(b+3*(k-7),b+3*(k-6)+1),
            -8:(3*(k-3)+2,b+3*(k-2)), -7:(3*(k-1)+2,b+3*(k-3)+1),
            -5:(3*(k-2)+2,b+3*(k-2)+1), -2:(b+3*(k-5),b+3*(k-1)+1),
            -1:(b+3*(k-2),None),
        }.get(r-a, (None,None))
    j, phase = divmod(r-n,3)
    if j <= 2:
        return {(1,0):(2,n+1), (1,1):(5,n+4), (2,1):(6,n+7)}.get((j,phase),(None,None))
    if phase == 0:
        return 3*j-1, n+3*j if j%2 else n+3*j-2
    s = 2*j-k-1
    if phase == 1 and s >= 3:
        return n+3*s, n+3*s+4
    return None,None


def neighbours(p):
    for axis in range(3):
        yield tuple(a + (i == axis) for i, a in enumerate(p))


def depth(n, p):
    return min(p[0], n-p[2])



def check_block_state(n, r, live):
    j, phase = divmod(r-n, 3)
    k = (n-2)//3
    if phase != 0 or not 3 <= j <= k-3:
        return
    inner = [b for b,p in sorted(live.items(), key=lambda item: item[1][1]) if depth(n,p) == 1]
    early = [3*i+2 for i in range(j-1,k-1)] + [n+1, n-3]
    ds = [n+3*t+1 for t in range(1,j)
          if t <= 2 or (t%2 == 1 and t+1 < j) or (t%2 == 0 and k+t < 2*j)]
    cs = [n+3*t for t in range(3,j,2) if 2*j <= k+t+1]
    late = sorted(ds+cs, key=lambda b:b+2*(b%3 == 2))
    require(inner == early+late, f'closed block state fails at rank {r}')


def route(n, shell, starts, ends):
    # Use literal graph augmentation for same-layer edges, independently of the row formulas.
    rows = defaultdict(set)
    for p in shell:
        rows[sum(p)].add(p)
    births = {sum(p): p for p in starts}
    deaths = {sum(p): p for p in ends}
    require(len(births) == len(starts) and len(deaths) == len(ends), 'nonunique rank label')
    paths = {0: [(0,0,0)]}
    live = {0:(0,0,0)}
    for r in range(3*n):
        check_block_state(n,r,live)
        ending = deaths.get(r)
        if ending is not None:
            require(live.pop(r-n-2, None) == ending, f'death at rank {r}')
        available = rows[r+1].copy()
        newborn = births.get(r+1)
        if newborn is not None:
            available.remove(newborn)
        after = {}
        for layer, label in enumerate(reversed(label_switches(n,r))):
            if label is None:
                continue
            p = live.pop(label, None)
            require(p is not None and depth(n,p) == layer, f'wrong crossing label at rank {r}')
            options = [q for q in neighbours(p) if q in available and depth(n,q) == 1-layer]
            require(len(options) == 1, f'crossing unavailable at rank {r}')
            q = options[0]
            available.remove(q)
            after[label] = q
        edges = {b: [q for q in neighbours(p) if q in available and depth(n,q) == depth(n,p)]
                 for b,p in live.items()}
        matched = {}

        def assign(b, seen):
            for q in edges[b]:
                if q in seen:
                    continue
                seen.add(q)
                if q not in matched or assign(matched[q], seen):
                    matched[q] = b
                    return True
            return False

        require(all(assign(b,set()) for b in sorted(live)), f'same-layer matching fails at rank {r}')
        require(set(matched) == available, f'incomplete row at rank {r}')
        after.update({b:q for q,b in matched.items()})
        for b,q in after.items():
            paths[b].append(q)
        if newborn is not None:
            after[r+1] = newborn
            paths[r+1] = [newborn]
        live = after
    return list(paths.values())



def check_guards(n, paths):
    def prefix(b, r):
        if b % 3 == 0:
            x, y = 0, b//3
        else:
            x, y = int(r > b), b//3+1
        return x, y, r-x-y

    for path in paths:
        b = sum(path[0])
        for p in path:
            r = sum(p)
            if r <= n-1:
                require(p == prefix(b,r), 'incorrect initial guard')
            if r >= 2*n+1:
                require(reflect(n,p) == prefix(2*n-2-b,3*n-r), 'incorrect final guard')


def check_source_coordinates(a, paths):
    size = a-1

    def weights(triple):
        count = Counter(triple)
        return tuple(count[i] for i in range(size))

    def compositions(total, slots):
        if slots == 1:
            yield (total,)
        else:
            for x in range(total+1):
                for tail in compositions(total-x,slots-1):
                    yield (x,*tail)

    def suffixes(weight):
        return tuple(sum(weight[i:]) for i in range(size))

    source = [[weights(p) for p in path] for path in paths]
    require(Counter(p for path in source for p in path) == Counter(compositions(3,size)),
            'source weight multiset')
    for path in source:
        for p,q in pairwise(path):
            delta = sorted(v-u for u,v in zip(suffixes(p),suffixes(q)))
            require(delta == [0]*(size-1)+[1], 'source suffix move')
            cp = tuple(size-v for v in q)
            cq = tuple(size-v for v in p)
            require(sum(cp) == sum(cq) == size**2-3, 'reflected source slice')
            reflected_delta = sorted(v-u for u,v in zip(suffixes(cp),suffixes(cq)))
            require(reflected_delta == delta, 'reflected source suffix move')


def main():
    data = json.loads(Path(__file__).with_name('bases.json').read_text())
    require(set(data) == {'inner','shells'}, 'wrong base keys')
    require(set(data['inner']) == {'5','7','11','13'}, 'missing inner base')
    require(set(data['shells']) == {'17','23','29'}, 'missing shell base')
    for size, packed in data['inner'].items():
        a = int(size)
        paths = read_paths(packed)
        inner = box(a-3)
        check_cover(paths,inner,a)
        if a == 13:
            require(endpoints(paths) == prescribed(10,inner), 'prescribed base endpoints')
        source_paths = paths + list(latest_face(a))
        check_cover(source_paths,box(a-2),a)
        check_source_coordinates(a,source_paths)
    current = read_paths(data['inner']['13'])
    # First replay the three literal shell certificates, then take sample steps of the written construction.
    for n in range(14,69,6):
        full = box(n)
        shell, starts, ends = expected_two_layer(n,full)
        if n <= 26:
            outside = read_paths(data['shells'][str(n+3)])
        else:
            outside = route(n,shell,starts,ends)
        check_cover(outside,shell,n+3)
        check_guards(n,outside)
        require(endpoints(outside) == (starts,ends), f'shell endpoints at width {n}')
        current = extend(current,2) + outside
        check_cover(current,full,n+3)
        st, en = prescribed(n,full)
        st = replace_start(st,(0,n-1,n-1),(0,n-2,n))
        require(endpoints(current) == (st,en), f'inner endpoints at width {n}')
        check_cover(current + list(latest_face(n+3)),box(n+1),n+3)
        current = one_layer(n+2,current)
        full = box(n+2)
        check_cover(current,full,n+5)
        st, en = prescribed(n+2,full)
        st = replace_start(st,(0,n,n),(0,n-1,n+1))
        require(endpoints(current) == (st,en), f'one-layer endpoints at width {n+2}')
        check_cover(current + list(latest_face(n+5)),box(n+3),n+5)
        print(f'inner widths {n}, {n+2}: both endpoint sets and complete source slices checked')
    for n in (104, 152):
        shell, starts, ends = expected_two_layer(n,box(n))
        paths = route(n,shell,starts,ends)
        check_cover(paths,shell,n+3)
        require(endpoints(paths) == (starts,ends), f'scaling control at width {n}')
        print(f'width {n}: uniform schedule passes an independent literal matching')
    print('PASS')


if __name__ == '__main__':
    main()
