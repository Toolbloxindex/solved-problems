"""Replay labelled host-11 histories after relabelling and changing coordinates."""
from itertools import permutations
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
HOST = 11
OLD_TO_NEW = (8, 0, 6, 2, 7, 5, 1, 4, 3)
PERMS = tuple(permutations(range(5)))
FULL = (1 << 9) - 1


def points(mask):
    return tuple(i for i in range(9) if mask & (1 << i))


def remap(mask, labels):
    return sum(1 << labels[i] for i in points(mask))


def changed_vectors(codes):
    result = [None] * 9
    for old, code in enumerate(codes):
        x = tuple(code // (3 ** i) % 3 for i in range(5))
        y = ((x[0] + x[4]) % 3, x[2], x[1], x[3], x[4])
        result[OLD_TO_NEW[old]] = tuple((1 + old % 2) * value % 3 for value in y)
    return result


def span_ranks(vectors):
    spans = [{(0,) * 5}]
    powers = (1, 3, 9, 27, 81, 243)
    ranks = [0]
    for mask in range(1, FULL + 1):
        p = points(mask)[0]
        previous = spans[mask ^ (1 << p)]
        vector = vectors[p]
        span = {
            tuple((a + scale * b) % 3 for a, b in zip(value, vector))
            for value in previous
            for scale in range(3)
        }
        spans.append(span)
        ranks.append(powers.index(len(span)))
    return ranks


def main():
    fields = (ROOT / "data/stage10/census.tsv").read_text().splitlines()[HOST].split()
    id_, size, count = map(int, fields[:3])
    assert id_ == HOST and size == 9
    bases = [int(x) for x in fields[3:3 + count]]
    codes = tuple(map(int, fields[3 + count:-1]))
    assert codes == (1, 3, 9, 27, 81, 4, 7, 10, 120)
    new_to_old = tuple(OLD_TO_NEW.index(i) for i in range(9))
    ranks = span_ranks(changed_vectors(codes))
    rank = [ranks[remap(s, OLD_TO_NEW)] for s in range(FULL + 1)]
    assert bases == [s for s in range(FULL + 1) if s.bit_count() == rank[s] == 5]
    closes = [sum(1 << p for p in range(9) if rank[s | (1 << p)] == rank[s])
              for s in range(FULL + 1)]

    def mask(*indices):
        return sum(1 << i for i in indices)

    assert rank[mask(0, 1, 5)] == 2
    contracted = mask(2, 3, 4)
    for subset in range(FULL + 1):
        if subset & ~mask(0, 1, 5, 6) == 0:
            assert rank[subset | contracted] - rank[contracted] == min(2, subset.bit_count())
    assert all(rank[s] + rank[FULL ^ s] > 5 for s in range(1, FULL))
    left, right = mask(0, 2, 3, 4, 6), mask(1, 3, 4, 7, 8)
    assert left in bases and right in bases
    for i in (2, 6):
        assert [j for j in points(right & ~left)
                if rank[left ^ mask(i, j)] == rank[right ^ mask(i, j)] == 5] == [8]
    print("Host 11: 58 bases, connected, triangle 015, contraction has U(2,4), "
          "exchange bottleneck {2,6} -> {8}.", flush=True)

    archive = ROOT / f"data/stage10/policies/{HOST:03d}.zst"
    raw = subprocess.check_output(["zstd", "-qdc", str(archive)])
    header = b"ROTA-TERNARY9-POLICY-v1\n11\n"
    assert raw.startswith(header)
    stride = 8 + count
    assert (len(raw) - len(header)) % stride == 0
    offsets = {
        (raw[i], int.from_bytes(raw[i + 1:i + 7], "little")): i + 8
        for i in range(len(header), len(raw), stride)
    }

    def assignments(basis):
        return permutations(points(basis))

    def match_exists(cols, basis):
        return any(all(ranks[col | (1 << OLD_TO_NEW[p])] == 5
                       for col, p in zip(cols, assignment))
                   for assignment in assignments(basis))

    final_checks = 0
    negative = None
    mutation = None
    for support in (31, 31 | 32, 31 | 32 | 64 | 128, FULL):
        incoming = [b for b in bases if b & ~support == 0]
        for trial in range(16):
            cols = [0] * 5
            history = []
            used = set()
            for depth in range(4):
                flats = [closes[remap(c, new_to_old)] for c in cols]
                order = sorted(range(5), key=lambda c: (flats[c], -c))
                key = 0
                for c in order:
                    key = (key << 9) | flats[c]
                selector = trial if trial < 2 else trial + sum((c + 1) * x for c, x in enumerate(cols))
                basis = incoming[selector % len(incoming)]
                previous = cols.copy()
                offset = offsets[depth, key] + bases.index(basis)
                perm = PERMS[raw[offset]]
                ordered_points = points(basis)
                placed = [None] * 5
                for c, j in zip(order, perm):
                    placed[c] = OLD_TO_NEW[ordered_points[j]]
                    occurrence = (depth, placed[c])
                    assert occurrence not in used
                    used.add(occurrence)
                    cols[c] |= 1 << placed[c]
                    assert ranks[cols[c]] == depth + 1
                history.append(tuple(new_to_old[p] for p in placed))

                if support == FULL and depth == 3 and negative is None:
                    for fourth in assignments(basis):
                        alternative = [c | (1 << OLD_TO_NEW[p]) for c, p in zip(previous, fourth)]
                        if any(ranks[c] != 4 for c in alternative):
                            continue
                        alt_flats = [closes[remap(c, new_to_old)] for c in alternative]
                        if len(set(alt_flats)) < 5:
                            continue
                        for j in range(7, 32):
                            if j.bit_count() < 3:
                                continue
                            common = FULL
                            for c, flat in enumerate(alt_flats):
                                if j & (1 << c):
                                    common &= flat
                            if rank[common] + j.bit_count() <= 5:
                                continue
                            bad_fifth = next(b for b in bases if (b & common).bit_count() == rank[common])
                            assert not match_exists(alternative, bad_fifth)
                            negative = (history[:3] + [fourth], alt_flats, j, points(bad_fifth))
                            bad_perm = tuple(ordered_points.index(fourth[c]) for c in order)
                            mutation = offset, PERMS.index(bad_perm)
                            break
                        if negative:
                            break
            assert len(used) == 20
            for basis in incoming:
                assert match_exists(cols, basis)
                final_checks += 1
    assert negative is not None and mutation is not None, "no distinct-flat terminal deficit found"
    print(f"64 labelled histories at supports 5, 6, 8, 9; {final_checks} explicit fifth-basis checks.")
    print(f"Legal alternative fourth move with distinct flats; rows, flats, "
          f"deficient column bitmask, fifth basis = {negative!r}")
    offset, code = mutation
    altered = bytearray(raw)
    assert altered[offset] != code
    altered[offset] = code
    for binary, expected in (("check", b"last basis matching disagrees with certificate"),
                             ("check-hall", b"terminal Hall deficit")):
        checker = ROOT / "scratch/redteam-10" / binary
        outcome = subprocess.run([checker, ROOT / "data/stage10/census.tsv", str(HOST)],
                                 input=altered, capture_output=True, check=False)
        assert outcome.returncode == 1 and outcome.stderr.strip() == expected, outcome
        print(f"{binary} rejected the distinct-flat mutation: {expected.decode()}")


if __name__ == "__main__":
    main()
