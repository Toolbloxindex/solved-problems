"""Generate oriented face pairings from colours and count Regina edge classes.

The checked input model is a Q block between two R ports at each matched
pair, with bivalent internal bindings permitted. No author code is imported.
"""
from functools import cache
from itertools import combinations, permutations, product

import regina


Q = (0, 0, 1, 1)
R = (0, 0, 1, 2)
VERTICES = tuple(range(4))
EDGES = tuple(combinations(VERTICES, 2))
LOCAL_EDGE = {edge: i for i, edge in enumerate(EDGES)}


def face_order(omitted):
    order = [i for i in VERTICES if i != omitted]
    if omitted % 2:
        order.reverse()
    return order


@cache
def maps(source, target, omitted, destination):
    """Match opposite induced boundary orientations using face order."""
    src = face_order(omitted)
    dst = face_order(destination)
    result = {}
    for image in permutations(dst):
        ranks = [dst.index(i) for i in image]
        if sum(a > b for a, b in combinations(ranks, 2)) % 2 == 0:
            continue
        shifts = {(target[b] - source[a]) % 3 for a, b in zip(src, image)}
        if len(shifts) == 1:
            permutation = dict(zip(src, image))
            permutation[omitted] = destination
            shift = shifts.pop()
            assert shift not in result
            result[shift] = regina.Perm4(*(permutation[i] for i in VERTICES))
    return result


@cache
def block_faces(switch):
    maps_by_face = []
    for face in VERTICES:
        allowed = [(other, p) for other in (2, 3)
                   for p in maps(Q, R, face, other).values()]
        assert len(allowed) == 1
        maps_by_face.append(allowed[0][1])
    ports = (0, 1, switch, 1 - switch)
    return tuple(zip(ports, maps_by_face))


@cache
def binding_map(shift):
    assert not maps(R, R, 0, 0)
    return maps(R, R, 0, 1)[shift]


def matchings(ports):
    if not ports:
        yield ()
        return
    a, *rest = ports
    for i, b in enumerate(rest):
        for other in matchings(rest[:i] + rest[i + 1:]):
            yield ((a, b), *other)


def expand(bindings, shifts, pairs, chains):
    shifts = list(shifts)
    bindings = list(bindings)
    blocks = []
    for (a, b), (switches, middle_shifts) in zip(pairs, chains, strict=True):
        assert len(switches) == len(middle_shifts) + 1
        for switch, s in zip(switches[:-1], middle_shifts):
            p = len(shifts)
            shifts.extend((s, s))
            bindings.append((p, p + 1))
            blocks.append((a, p, switch))
            a = p + 1
        blocks.append((a, b, switches[-1]))
    gluings = []
    for cycle in bindings:
        for i, a in enumerate(cycle):
            gluings.append((a, 0, cycle[(i + 1) % len(cycle)], binding_map(shifts[a])))
    for q, (a, b, switch) in enumerate(blocks, start=len(shifts)):
        for f, (port, p) in enumerate(block_faces(switch)):
            gluings.append((q, f, (a, b)[port], p))
    return len(shifts) + len(blocks), gluings


def make_triangulation(size, gluings):
    tri = regina.Triangulation3()
    tets = tri.newTetrahedra(size)
    for a, f, b, perm in gluings:
        tets[a].join(f, tets[b], perm)
    return tri, tets


def boundary_matching(tets, ports):
    entries = []
    for face in (0, 1):
        ids = []
        vertices = {R[i]: i for i in VERTICES if i != face}
        for p in ports:
            for c in range(3):
                pair = tuple(sorted((vertices[c], vertices[(c + 1) % 3])))
                ids.append(tets[p].edge(LOCAL_EDGE[pair]).index())
        assert len(set(ids)) == len(ids)
        entries.append(ids)
    assert set(entries[0]) == set(entries[1])
    return tuple(entries[1].index(i) for i in entries[0])


def local_paths():
    states = {}
    checked = 0
    for length in range(1, 6):
        for switches in product((0, 1), repeat=length):
            for shifts in product((1, 2), repeat=length - 1):
                size, gluing = expand((), (0, 0), ((0, 1),), ((switches, shifts),))
                tri, tets = make_triangulation(size, gluing)
                if (switches, shifts) == ((0,) * length, (1,) * (length - 1)):
                    state = "A"
                elif (switches, shifts) == ((1,) * length, (2,) * (length - 1)):
                    state = "B"
                else:
                    state = "C"
                matching = boundary_matching(tets, (0, 1))
                assert states.setdefault(state, matching) == matching
                internal = tri.countEdges() - length - 6
                assert internal == 2 * (length - 1) - (state == "C")
                checked += 1
    assert len(set(states.values())) == 3
    print(f"Raw open paths, lengths 1 through 5: {checked}")
    for state, matching in sorted(states.items()):
        print(state, matching)


def exhaustive_bouquets_and_trivalent_cores():
    representatives = {"A": ((0,), ()), "B": ((1,), ()), "C": ((1, 0), (2,))}
    survivors = []
    total = 0
    for bindings in (((0, 1, 2, 3),), ((0, 1, 2), (3, 4, 5))):
        count = sum(map(len, bindings))
        twists = [s for s in product(range(3), repeat=count)
                  if all(sum(s[i] for i in binding) % 3 for binding in bindings)]
        for pairs in matchings(list(range(count))):
            connected = count == 4 or any(a < 3 <= b for a, b in pairs)
            assert connected
            accepted = []
            for labels in product(representatives, repeat=len(pairs)):
                chains = tuple(representatives[label] for label in labels)
                for shifts in twists:
                    size, gluing = expand(bindings, shifts, pairs, chains)
                    tri, _ = make_triangulation(size, gluing)
                    if tri.countEdges() == size + 1:
                        accepted.append((shifts, labels))
                    total += 1
            if count == 4:
                assert len(accepted) == 6 and all("C" not in labels for _, labels in accepted)
                survivors.extend((bindings, pairs, shifts, labels) for shifts, labels in accepted)
            else:
                assert not accepted
            print(pairs, sorted(("".join(map(str, s)), "".join(a)) for s, a in accepted))
    assert total == 132678 and len(survivors) == 18
    print(f"Raw labelled core gluing count: {total}; surviving rows: {len(survivors)}")
    return survivors


def homology_spots(survivors):
    lengths = ((1, 1), (1, 2), (2, 1), (1, 8), (8, 1), (2, 2),
               (2, 17), (17, 2), (7, 11), (11, 7))
    closed = ideal = 0
    for bindings, pairs, shifts, labels in survivors:
        for ks in lengths:
            chains = tuple(((label == "B",) * k, (1 + (label == "B"),) * (k - 1))
                           for label, k in zip(labels, ks, strict=True))
            size, gluing = expand(bindings, shifts, pairs, chains)
            tri, _ = make_triangulation(size, gluing)
            assert tri.isValid() and tri.isOrientable() and tri.countEdges() == size + 1
            if not tri.isClosed():
                ideal += 1
                continue
            assert tri.countVertices() == 1
            homology = tri.homology()
            target = 3 * (2 * sum(ks) + 1)
            assert homology != regina.AbelianGroup(0, [target])
            closed += 1
    print(f"Boundary and longer lengths: {closed} closed homology obstructions; {ideal} ideal")
    assert closed == 140 and ideal == 40


if __name__ == "__main__":
    print(f"Regina {regina.versionString()}")
    local_paths()
    homology_spots(exhaustive_bouquets_and_trivalent_cores())
