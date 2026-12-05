"""Run and replay the Sano action-matrix certificates over odd prime fields."""

import argparse
import hashlib
import json
import os
import signal
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
METER = Path("/var/lib/conjecture-bridge-send/meter.json")
FIELDS = (3, 5, 7)


def digest(value):
    encoded = json.dumps(value, separators=(",", ":"), sort_keys=True).encode()
    return hashlib.sha256(encoded).hexdigest()


def rank(columns, p):
    """Incremental column-space basis, with triangular leading coordinates."""
    basis = {}
    for original in columns:
        v = [x % p for x in original]
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in basis:
                inverse = pow(x, -1, p)
                basis[i] = [y * inverse % p for y in v]
                break
            v = [(y - x * z) % p for y, z in zip(v, basis[i], strict=True)]
    return len(basis)


def kernel(columns, rows, p):
    """RREF in the opposite direction, then the vectors of the free variables."""
    n = len(columns)
    a = [[c[i] % p for c in columns] for i in range(rows)]
    pivots = []
    for c in range(n):
        pos = len(pivots)
        candidate = next((i for i in range(pos, rows) if a[i][c]), None)
        if candidate is None:
            continue
        a[pos], a[candidate] = a[candidate], a[pos]
        inverse = pow(a[pos][c], -1, p)
        a[pos] = [v * inverse % p for v in a[pos]]
        for j in range(rows):
            if j != pos and a[j][c]:
                multiple = a[j][c]
                a[j] = [(y - multiple * z) % p for y, z in zip(a[j], a[pos], strict=True)]
        pivots.append(c)
    for free in sorted(set(range(n)) - set(pivots)):
        vector = [0] * n
        vector[free] = 1
        for i, c in enumerate(pivots):
            vector[c] = -a[i][free] % p
        assert all(sum(x * y for x, y in zip(v, vector, strict=True)) % p == 0 for v in a)
        yield vector


def measures(dims, sparse, p):
    a, b, c, d = dims
    assert min(dims) >= 0
    shapes = [(c, a), (d, a), (c, b)]
    matrices = [[[0] * rows for _ in range(cols)] for rows, cols in shapes]
    for matrix, row, column, value in sparse:
        assert 0 <= matrix < len(shapes)
        rows, cols = shapes[matrix]
        assert 0 <= row < rows and 0 <= column < cols
        table = matrices[matrix]
        assert 0 < value < p and table[column][row] == 0
        table[column][row] = value
    x, e1, e2 = matrices
    block = [v + w for v, w in zip(x, e1, strict=True)] + [v + [0] * d for v in e2]
    r1, r2, r3 = rank(block, p), rank(e1, p), rank(e2, p)
    r = r1 - r2 - r3
    x_kernel = [[sum(col[i] * w for col, w in zip(x, v, strict=True)) % p for i in range(c)]
                for v in kernel(e1, d, p)]
    assert r == rank(x_kernel + e2, p) - r3 and r >= 0
    return {"r": r, "block_rank": r1, "e1_rank": r2, "e2_rank": r3}


def budget(start_meters, deadline):
    header = (ROOT / "PLAN.md").read_text().split("---", 2)[1]
    state, = (line.split(": ", 1)[1] for line in header.splitlines() if line.startswith("status: "))
    if state != "active":
        raise RuntimeError(f"director status is {state}")
    remaining = json.loads(METER.read_text())["windows"][0]["remaining"]
    if time.time() >= deadline or remaining <= start_meters - 3:
        raise RuntimeError(f"stage budget reached, meter {remaining}")
    return remaining


def memory():
    fields = dict(line.split(":", 1) for line in Path("/proc/meminfo").read_text().splitlines())
    return int(fields["MemAvailable"].split()[0])


def scheduler():
    return subprocess.run(
        ["systemctl", "is-active", "--quiet", "lts-factory-scheduler.service"], check=False
    ).returncode == 0


def invoke(row, p, reverse, args):
    profile = ROOT / ".scratch" / (args.output.name + ".time")
    command = ["/usr/bin/time", "-f", "%U %S %e %M", "-o", str(profile),
               str(args.backend), str(p)]
    if reverse:
        command.append("reverse-ties")
    diagram = "".join(" ".join(str(a) for a in c) + "\n" for c in row["pd"])
    env = dict(os.environ, RAYON_NUM_THREADS="1")
    started = time.monotonic()
    with subprocess.Popen(command, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, start_new_session=True, env=env) as child:
        payload = diagram
        min_memory = memory()
        try:
            while True:
                budget(args.start_meter, args.deadline)
                available = memory()
                min_memory = min(min_memory, available)
                if available < 6 * 1024**2 and scheduler():
                    os.killpg(child.pid, signal.SIGSTOP)
                    while memory() < 6 * 1024**2 and scheduler():
                        budget(args.start_meter, args.deadline)
                        time.sleep(2)
                    os.killpg(child.pid, signal.SIGCONT)
                if time.monotonic() - started > args.case_cap:
                    raise RuntimeError(f"per-case timeout on {row['id']}, F{p}")
                try:
                    output, err = child.communicate(payload, timeout=1)
                    break
                except subprocess.TimeoutExpired:
                    payload = None
        except BaseException:
            os.killpg(child.pid, signal.SIGKILL)
            child.communicate()
            raise
        if child.returncode:
            raise RuntimeError(f"{row['id']}, F{p}, reverse={reverse}: {err}")
    user, sys, wall, rss = profile.read_text().split()
    head, *entries = output.splitlines()
    tag, *dim_fields = head.split()
    assert tag == "dims" and len(dim_fields) == 4
    dims = list(map(int, dim_fields))
    sparse = [list(map(int, entry.split())) for entry in entries]
    return {
        "id": row["id"], "role": row["role"], "crossings": len(row["pd"]),
        "pd_sha256": digest(row["pd"]), "field": p, "reverse_ties": reverse,
        "dims": dims, "entries": sparse, "ranks": measures(dims, sparse, p),
        "cpu_s": round(float(user) + float(sys), 2), "wall_s": float(wall),
        "rss_kib": int(rss), "available_min_kib": min_memory,
    }


def check_expected(row, r):
    expected = row.get("expected_r")
    if expected is not None:
        assert r == expected, (row["id"], r, expected)
    if "expected_min_r" in row:
        assert r >= row["expected_min_r"], (row["id"], r)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, default=ROOT / ".scratch/yui/target/release/examples/lts_sano")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--field", type=int, action="append", choices=FIELDS)
    parser.add_argument("--reverse-ties", action="store_true")
    parser.add_argument("--id", action="append")
    parser.add_argument("--role", action="append")
    parser.add_argument("--start-meter", type=float)
    parser.add_argument("--deadline", type=float)
    parser.add_argument("--case-cap", type=float, default=300.0)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    diagrams = {r["id"]: r for r in json.loads((ROOT / "data/diagrams.json").read_text())}
    if args.verify:
        checked = 0
        for line in args.output.read_text().splitlines():
            cert = json.loads(line)
            row = diagrams[cert["id"]]
            assert cert["field"] in FIELDS and cert["pd_sha256"] == digest(row["pd"])
            assert cert["crossings"] == len(row["pd"]) and cert["role"] == row["role"]
            assert measures(cert["dims"], cert["entries"], cert["field"]) == cert["ranks"]
            check_expected(row, cert["ranks"]["r"])
            checked += 1
        print(f"Checked {checked} diagram hashes and exact action-matrix calculations.")
        return

    if args.start_meter is None:
        args.start_meter = json.loads(METER.read_text())["windows"][0]["remaining"]
    if args.deadline is None:
        args.deadline = time.time() + 3 * 60 * 60
    if args.id or args.role:
        assert set(args.id or []) <= diagrams.keys()
    rows = [r for r in diagrams.values() if
            (not (args.id or args.role) or r["id"] in (args.id or []) or r["role"] in (args.role or []))]
    with args.output.open("x", encoding="utf-8") as file:
        for row in rows:
            for field in args.field or [3]:
                result = invoke(row, field, args.reverse_ties, args)
                file.write(json.dumps(result, separators=(",", ":")) + "\n")
                file.flush()
                print(result["id"], field, result["dims"], result["ranks"], result["cpu_s"], flush=True)
                check_expected(row, result["ranks"]["r"])


if __name__ == "__main__":
    main()
