"""Reject malformed census rows and game policies, including a legal losing move."""
from itertools import permutations
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "data/stage10/census.tsv"
WORK = ROOT / "scratch/stage10"
PERMUTATIONS = tuple(permutations(range(5)))
HOST = 276


def require_failure(command, expected, data=None):
    outcome = subprocess.run(command, input=data, capture_output=True, check=False)
    error = outcome.stderr.decode().strip()
    if outcome.returncode != 1 or error != expected:
        raise RuntimeError(f"expected {expected!r}, got {outcome.returncode}, {error!r}")
    print(error, flush=True)


def census_controls():
    command = [WORK / "census_check", WORK / "invalid-census.tsv"]
    original = TABLE.read_text().splitlines()
    wrong_count = original[0].split()
    wrong_count[-1] = str(int(wrong_count[-1]) + 1)
    point_repeat = original[0].split()
    point_repeat[-2] = point_repeat[-3]
    for name, lines in [
        ("orbit size disagrees", [" ".join(wrong_count)]),
        ("duplicate projective point", [" ".join(point_repeat)]),
        ("uncovered normalized presentations", original[:-1]),
    ]:
        command[-1].write_text("\n".join(lines) + "\n")
        require_failure(command, name)
    command[-1].unlink()


def policy_controls():
    command = [WORK / "check", TABLE, str(HOST)]
    archive = ROOT / f"data/stage10/policies/{HOST:03d}.zst"
    stream = subprocess.run(["zstd", "-qdc", archive], check=True, capture_output=True).stdout
    header = stream.index(b"\n", stream.index(b"\n") + 1) + 1
    host = TABLE.read_text().splitlines()[HOST].split()
    count = int(host[2])
    bases = [int(x) for x in host[3:3 + count]]
    assert stream[header] == 0 and stream[header + 7] == 255
    padded = bytearray(stream)
    padded[header + 6] |= 128
    illegal_code = bytearray(stream)
    illegal_code[header + 8] = 120
    missing_root = stream[:header] + stream[header + 8 + count:]
    duplicate_root = stream + stream[header:header + 8 + count]
    for expected, data in [
        ("nonzero state padding", padded),
        ("invalid or missing permutation", illegal_code),
        ("invalid or missing permutation", stream[:-1]),
        ("missing root", missing_root),
        ("duplicate position", duplicate_root),
    ]:
        require_failure(command, expected, data)

    rank = [max((s & b).bit_count() for b in bases) for s in range(512)]
    close = [sum(1 << x for x in range(9) if rank[s | (1 << x)] == rank[s])
             for s in range(512)]
    for pos in range(header, len(stream), 8 + count):
        assert stream[pos + 7] == 255
        if stream[pos] != 3:
            continue
        masks = int.from_bytes(stream[pos + 1:pos + 7], "little")
        flats = [masks >> (9 * x) & 511 for x in (4, 3, 2, 1, 0)]
        for row, basis in enumerate(bases):
            points = [1 << x for x in range(9) if basis >> x & 1]
            for reply, perm in enumerate(PERMUTATIONS):
                if any(flat & points[x] for flat, x in zip(flats, perm)):
                    continue
                new = [close[flat | points[x]] for flat, x in zip(flats, perm)]
                if len(set(new)) == 5:
                    continue
                broken = bytearray(stream)
                assert broken[pos + 8 + row] != reply
                broken[pos + 8 + row] = reply
                print(f"legal losing fourth move: flats={flats}, basis={basis}, reply={reply}, next={new}")
                require_failure(command, "last basis matching disagrees with certificate", broken)
                return
    raise RuntimeError("no reachable negative fourth-move control")


if __name__ == "__main__":
    census_controls()
    policy_controls()
