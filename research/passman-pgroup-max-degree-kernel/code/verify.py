"""Validate complete catalogue log coverage and summarize exact outcomes."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
COUNTS = {
    2: (1, 2, 5, 14, 51, 267),
    3: (1, 2, 5, 15, 67, 504, 9310),
    5: (1, 2, 5, 15, 77, 684),
    7: (1, 2, 5, 15, 83, 860),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_scan(p, counts):
    orders = defaultdict(list)
    started = []
    completed = []
    for line in (DATA / f"scan-{p}.csv").read_text().splitlines():
        if line.startswith("# start ") or line.startswith("# complete "):
            _, marker, prime, n, size = line.split()
            require(int(prime) == p, line)
            markers = started if marker == "start" else completed
            markers.append((int(n), int(size)))
        elif line.startswith("# COUNTEREXAMPLE"):
            raise ValueError(line)
        elif not line.startswith("#"):
            prime, n, group_id, e, top_count, socle, tested, group_class, ms = map(int, line.split(","))
            require(prime == p and p ** (2 * e) * top_count <= p**n, line)
            require(1 <= group_class <= max(1, n - 1), line)
            require(1 <= socle <= 1 + (p - 1) * tested and socle % (p - 1) == 1 % (p - 1), line)
            require(e >= p or socle == 1, line)
            require(ms >= 0, line)
            orders[n].append((group_id, e, socle, ms, group_class, tested))
    expected = list(enumerate(counts, start=1))
    require(started == completed == expected, f"incomplete run for p={p}")
    require(set(orders) == set(range(1, len(counts) + 1)), f"unexpected orders for p={p}")
    require(not (DATA / f"scan-{p}.stderr").read_text(), f"GAP reported an error for p={p}")
    tested_total = 0
    for n, count in expected:
        rows = orders[n]
        require([row[0] for row in rows] == list(range(1, count + 1)), f"wrong IDs at p={p}, n={n}")
        exponents = Counter(row[1] for row in rows)
        reviewed = sum(row[1] < p for row in rows)
        tested_total += reviewed
        bad = sum(row[2] != 1 for row in rows)
        high_class = sum(row[4] >= p for row in rows)
        lines = sum(row[5] for row in rows)
        cpu = sum(row[3] for row in rows) / 1000
        print(f"p={p} n={n} groups={count} eligible={reviewed} nontrivial={bad} "
              f"e_counts={dict(sorted(exponents.items()))} class_ge_p={high_class} lines={lines} "
              f"measured_cpu_s={cpu:.3f} mean_ms={1000 * cpu / count:.2f}")
    return tested_total


def verify_descendants():
    completions = []
    counts = Counter()
    checked = {}
    eligible = 0
    pc_codes = set()
    for line in (DATA / "descendants.csv").read_text().splitlines():
        if line.startswith("# complete "):
            completions.append(tuple(map(int, line.split()[2:])))
        elif line.startswith("# checked "):
            p, n, seed_id, count = map(int, line.split()[2:])
            checked[p, n, seed_id] = count
        elif not line.startswith("#"):
            p, n, seed_id, _, e, top_count, socle, tested, group_class, ms, pc_code = map(int, line.split(","))
            require(p ** (2 * e) * top_count <= p ** (n + 1), line)
            require(1 <= socle <= 1 + (p - 1) * tested and ms >= 0 and pc_code > 0, line)
            require(n - 1 <= group_class <= n and (e >= p or socle == 1), line)
            counts[p, n, seed_id] += 1
            eligible += e < p
            pc_codes.add((p, n, pc_code))
    require(completions == [(3, 7, 2), (5, 6, 2), (7, 6, 2)], "incomplete descendant run")
    require(counts == Counter(checked), "descendant counts do not match seed summaries")
    require(not (DATA / "descendants.stderr").read_text(), "GAP reported a descendant error")
    print(f"descendant_rows={sum(counts.values())} eligible={eligible} "
          f"distinct_pc_codes={len(pc_codes)} counts={dict(sorted(counts.items()))}")


def verify_replay(directory):
    def without_timings(path):
        return [line if line.startswith("#") else line.rsplit(",", 1)[0]
                for line in path.read_text().splitlines()]

    for prime in (3, 5, 7):
        require(not (directory / f"replay-{prime}.stderr").read_text(),
                f"replay error for p={prime}")
        require(without_timings(directory / f"replay-{prime}.csv") ==
                without_timings(DATA / f"scan-{prime}.csv"), f"replay mismatch for p={prime}")
    print("all 11,654 odd-prime catalogue rows match the GAP replay after dropping CPU timings")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--replays", type=Path, help="directory containing odd-prime replay logs")
    args = parser.parse_args()
    eligible = sum(verify_scan(p, counts) for p, counts in COUNTS.items() if p != 2)
    verify_scan(2, COUNTS[2])
    print(f"odd_prime_catalogue_groups={sum(sum(COUNTS[p]) for p in (3, 5, 7))} eligible={eligible}")
    verify_descendants()
    require(not (DATA / "crosscheck.stderr").read_text(), "GAP reported a table cross-check error")
    require((DATA / "controls.txt").read_text().count("control=") == 4, "missing table controls")
    require((DATA / "crosscheck.txt").read_text().count("table [") == 4, "missing follow-up tables")
    require("[ 27, 2, 3, 3 ]" in (DATA / "crosscheck.txt").read_text(), "missing sharpness control")
    require(not (DATA / "class4-control.stderr").read_text(), "GAP reported a class-four error")
    require((DATA / "class4-control.txt").read_text().splitlines() == [
        "order=1953125 class=4 top_degree=125 top_count=100 central_socle_order=1 tested_lines=6",
        "kill_first=0 kill_second=20 kill_both=0 avoid_both=80",
    ], "unexpected class-four control output")
    if args.replays is not None:
        verify_replay(args.replays)
    print("log checks complete")


if __name__ == "__main__":
    main()
