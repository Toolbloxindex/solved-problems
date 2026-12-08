"""Merge the completed split SmallGroups scans into the serial log format."""
from pathlib import Path

PARTS = Path(__file__).resolve().parents[1] / "data" / "parts"


def load(name):
    lines = (PARTS / f"{name}.tsv").read_text().splitlines()
    assert lines and lines[0].startswith("VERSIONS\t"), name
    return lines[0], lines[1:]


def order(line):
    kind, key, *_ = line.split("\t")
    assert kind in {"DIXON", "SMALL", "SMALL_SKIP"}
    return int(key.split(".")[0])


def main():
    version, prefix = load("through-1599")
    prefix = [line for line in prefix if order(line) <= 1599]
    assert prefix and order(prefix[-1]) == 1599
    next_id = 1
    class_sum, pair_sum, hit_sum, largest, cpu_ms, skipped = 0, 0, 0, 0, 0, 0
    dixon = []
    for shard in range(1, 5):
        shard_version, lines = load(f"1600-{shard}")
        assert shard_version == version and lines
        for line in lines[:-1]:
            assert line.startswith("DIXON\t1600.")
            dixon.append(line)
        kind, *stats = lines[-1].split("\t")
        assert kind == "SMALL_PART", lines[-1]
        n, first, last, classes, compared, hits, maximum, time, excluded = map(int, stats)
        assert n == 1600 and first == next_id and first <= last and hits == 0
        assert excluded <= last - first + 1
        next_id = last + 1
        class_sum += classes
        pair_sum += compared
        hit_sum += hits
        largest = max(largest, maximum)
        cpu_ms += time
        skipped += excluded
    assert next_id == 10282
    summary = ["SMALL", 1600, next_id - 1, class_sum, pair_sum, hit_sum, largest, cpu_ms, skipped]
    suffix_version, suffix = load("from-1601")
    assert suffix_version == version
    assert suffix and order(suffix[0]) == 1601 and order(suffix[-1]) == 2000
    print("\n".join([version, *prefix, *dixon, "\t".join(map(str, summary)), *suffix]))


if __name__ == "__main__":
    main()
