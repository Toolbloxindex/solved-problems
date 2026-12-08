"""Reproduce the controls and scan deterministic subsets of McKay's catalogues."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import random
import resource
import subprocess
import sys
import time

from toric import (
    GraphIdeal, all_edge_gvd, branch_ideal, buchberger, fixed_order,
    graph6, incidence, incidence_rank, is_bipartite_connected, minimal_masks,
    squarefree_heads, support, support_primes,
)


ROOT = Path(__file__).resolve().parents[1]
METER = Path("/var/lib/conjecture-bridge-send/meter.json")
CONTROLS = {
    "K2,3": (5, ((0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4))),
    "bowtie": (5, ((1, 2), (0, 1), (0, 2), (0, 3), (3, 4), (0, 4))),
    "two triangles and a bridge": (6, ((1, 2), (0, 1), (0, 2), (0, 3),
                                     (3, 4), (4, 5), (3, 5))),
    "two triangles and a two-edge path": (
        7, ((1, 2), (0, 1), (0, 2), (0, 6), (3, 4), (4, 5), (3, 5), (3, 6))
    ),
}


def exponent_vector(size, indices):
    return tuple(indices.count(i) for i in range(size))


def controls():
    for name, (n, edges) in CONTROLS.items():
        graph = GraphIdeal(n, edges)
        order = tuple(sorted(range(len(edges)), key=lambda i: (i != 1, i)))
        basis = graph.toric_lex(order)

        def monomial(*indices):
            return exponent_vector(graph.m, indices)

        if name == "K2,3":
            expected = [(monomial(i, j+3), monomial(j, i+3))
                        for i in range(3) for j in range(i+1, 3)]
        elif name == "bowtie":
            expected = [(monomial(1, 2, 4), monomial(0, 3, 5))]
        elif name == "two triangles and a bridge":
            expected = [(monomial(1, 2, 4, 6), monomial(0, 3, 3, 5))]
        else:
            expected = [basis[0]]
            assert len(basis) == 1 and all(max(m) == 2 for m in basis[0])
        assert {frozenset(pair) for pair in basis} == {frozenset(pair) for pair in expected}
        for a, b in expected:
            assert incidence(n, edges, a) == incidence(n, edges, b)
        independent = buchberger(expected, order)
        assert independent == basis
        gvd, nodes, certificate = all_edge_gvd(graph, order)
        assert gvd == (n != 7)
        squarefree = squarefree_heads(basis)
        assert squarefree == (n != 7)
        fixed = None
        if squarefree:
            fixed = fixed_order(graph.active, minimal_masks(support(a) for a, _ in basis), order)
            assert fixed[1] is None
        if name == "two triangles and a bridge":
            bridge_first = (3,) + tuple(i for i in order if i != 3)
            assert not squarefree_heads(graph.toric_lex(bridge_first))
        print(json.dumps({"control": name, "edges": edges, "lex_order": order, "basis": basis,
                          "gvd": gvd, "gvd_nodes": nodes, "gvd_certificate": certificate,
                          "fixed_order_check": fixed, "squarefree": squarefree}, sort_keys=True))


def orders(graph_id, m, count):
    first = tuple(range(m))
    yield first
    if count == 1:
        return
    yield first[::-1]
    seen = {first, first[::-1]}
    rng = random.Random(graph_id)
    while len(seen) < count:
        order = tuple(rng.sample(first, m))
        if order not in seen:
            seen.add(order)
            yield order


def scan_graph(graph_id, count):
    n, edges = graph6(graph_id)
    record = {"graph6": graph_id, "edges": len(edges)}
    if is_bipartite_connected(n, edges):
        return record | {"category": "bipartite"}
    graph = GraphIdeal(n, edges)
    circuit = graph.cubic_or_quartic_circuit()
    if circuit is None:
        return record | {"category": "no-cubic-quartic-circuit"}
    checked = 0
    witnesses = []
    failures = []
    fixed_nodes = 0
    for order in orders(graph_id, graph.m, count):
        checked += 1
        basis = graph.toric_lex(order)
        if not squarefree_heads(basis):
            continue
        nodes, failed = fixed_order(graph.active, minimal_masks(support(a) for a, _ in basis), order)
        witnesses.append(order)
        fixed_nodes += nodes
        if failed:
            path, initial_facets = failed
            active, branch = branch_ideal(graph, order, basis, path)
            primes = support_primes(active, branch)
            ranks = [incidence_rank(n, edges, mask) for mask in primes]
            assert len(set(ranks)) > 1, (graph_id, order, path, primes, ranks, initial_facets)
            failures.append({"order": order, "path": path, "branch_basis": branch,
                             "prime_supports": primes, "dimensions": ranks,
                             "initial_facets": initial_facets, "root_basis": basis})
    gvd_result = None
    if witnesses:
        if len(failures) == len(witnesses):
            gvd, nodes, certificate = all_edge_gvd(graph, witnesses[0])
            gvd_result = {"gvd": gvd, "nodes": nodes, "certificate": certificate}
        else:
            gvd_result = {"gvd": True, "method": "fixed-order Theorem 6.6"}
    return record | {"category": "target", "circuit": circuit, "orders_checked": checked,
                     "witnesses": witnesses, "fixed_states": fixed_nodes,
                     "statement_c_failures": failures, "gvd_result": gvd_result}


def read_catalogue(n, per_size):
    catalogue = ROOT / "data" / f"graph{n}c.g6"
    rows = catalogue.read_text().splitlines()
    assert len(rows) == {6: 112, 7: 853, 8: 11117, 9: 261080}[n]
    if per_size is None:
        return rows
    strata = defaultdict(list)
    for row in rows:
        _, edges = graph6(row)
        strata[len(edges)].append(row)
    return [row for m, group in sorted(strata.items()) if m >= n
            for row in sorted(group, key=lambda x: sha256(x.encode("ascii")).digest())[:per_size]]


def budget_status():
    with METER.open() as stream:
        return json.load(stream)["windows"][0]["remaining"]


def machine_ready():
    with open("/proc/meminfo") as stream:
        available = next(int(line.split()[1]) for line in stream if line.startswith("MemAvailable:"))
    if available >= 6 * 1024**2:
        return True
    services = subprocess.run(
        ["systemctl", "list-units", "lts-factory-*", "--type=service", "--state=running",
         "--no-legend", "--no-pager"], capture_output=True, text=True, check=True
    ).stdout
    return not services.strip()


def scan(args):
    n = args.vertices
    catalogue = read_catalogue(n, args.per_edge_count)
    started = time.monotonic()
    counts = Counter()
    timings = defaultdict(list)
    stopped = None
    with args.output.open("w", buffering=1) as stream:
        for i, graph_id in enumerate(catalogue):
            if time.monotonic() - started >= args.seconds:
                stopped = "scan time limit"
                break
            if (ROOT / "PLAN.md").read_text().splitlines()[1].strip() != "status: active":
                stopped = "campaign inactive"
                break
            if args.meter_start is not None and args.meter_start - budget_status() >= 3:
                stopped = "meter limit"
                break
            if not machine_ready():
                stopped = "factory services active and memory below 6 GiB"
                break
            t0 = time.process_time()
            result = scan_graph(graph_id, args.orders)
            cpu = time.process_time() - t0
            timings[result["edges"]].append(cpu)
            stream.write(json.dumps(result, sort_keys=True, separators=(",", ":")) + "\n")
            counts["processed"] += 1
            counts[result["category"]] += 1
            if result["category"] != "target":
                continue
            counts["orders"] += result["orders_checked"]
            counts["fixed_states"] += result["fixed_states"]
            counts["squarefree_orders"] += len(result["witnesses"])
            counts["graphs_with_witness"] += bool(result["witnesses"])
            counts["statement_c_failures"] += len(result["statement_c_failures"])
            counts["graphs_with_statement_c_failure"] += bool(result["statement_c_failures"])
            gvd_result = result["gvd_result"]
            if gvd_result is not None:
                counts["gvd_yes" if gvd_result["gvd"] else "gvd_no"] += 1
                counts["unrestricted_searches"] += "nodes" in gvd_result
                if not gvd_result["gvd"]:
                    stopped = "counterexample candidate"
                    break
            if i % 25 == 0:
                print(n, i + 1, len(catalogue), counts["statement_c_failures"], file=sys.stderr)
    print(json.dumps({
        "vertices": n, "selected": len(catalogue), "orders_per_target": args.orders,
        "counts": counts, "seconds": time.monotonic() - started,
        "cpu_seconds": sum(sum(v) for v in timings.values()),
        "cpu_by_edge_count": {m: {"graphs": len(times), "sum": sum(times), "max": max(times)}
                              for m, times in timings.items()},
        "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "stop": stopped,
    }, indent=2, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("controls")
    run = commands.add_parser("scan")
    run.add_argument("vertices", type=int, choices=range(6, 10))
    run.add_argument("--orders", type=int, choices=range(1, 25), default=8)
    run.add_argument("--per-edge-count", type=int)
    run.add_argument("--seconds", type=float, default=900)
    run.add_argument("--meter-start", type=float)
    run.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.command == "controls":
        controls()
    else:
        scan(args)


if __name__ == "__main__":
    main()
