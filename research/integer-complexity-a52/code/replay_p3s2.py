"""Verify the P3S2 manifest, then regenerate and compare both pipelines."""

import argparse
from collections import Counter
import gzip
from hashlib import file_digest, sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / 'data/p3s2'
DIAGNOSTICS = {'cpu_s', 'search_nodes'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_manifest():
    with (EVIDENCE / 'SHA256SUMS').open() as manifest:
        for line in manifest:
            digest, name = line.rstrip('\n').split('  ', 1)
            with (ROOT / name).open('rb') as artifact:
                require(digest == file_digest(artifact, 'sha256').hexdigest(),
                        f'SHA-256 mismatch for {name}')


def read_log(path, last):
    runs = [json.loads(line) for line in path.read_text().splitlines()]
    require([r['a'] for r in runs] == list(range(10, last+1)), f'incomplete log {path}')
    return {r['a']: r for r in runs}


def comparable(record):
    return {k: v for k, v in record.items() if k not in DIAGNOSTICS}


def compare(primary, independent, last):
    a_log = read_log(primary, last)
    b_log = read_log(independent, last)
    for a, record in a_log.items():
        require(comparable(record) == comparable(b_log[a]), f'pipeline disagreement at a={a}')
        require(record['witness'] is None, f'saving witness at a={a}')
    return a_log, b_log


def verify_cases(path, expected):
    cases = sha256()
    cover = sha256(b'[')
    counts = Counter()
    total = 0
    with gzip.open(path, 'rb') as archive:
        for line in archive:
            cases.update(line)
            tree, cost, reason = json.loads(line)
            category, *detail = reason
            require(category in ('root', 'constant', 'interval', 'searched'),
                    f'invalid case in {path.name}, row {total+1}')
            counts[category] += 1
            if category == 'searched':
                require(bool(detail), f'missing shifts in {path.name}, row {total+1}')
                counts['shifts'] += len(detail)
            else:
                require(not detail, f'unexpected shifts in {path.name}, row {total+1}')
            if total:
                cover.update(b',')
            cover.update(json.dumps([tree, cost], separators=(',', ':')).encode('ascii'))
            total += 1
    cover.update(b']')
    require(total == expected['pairs'] and dict(counts) == expected['case_counts'],
            f'case counts disagree in {path.name}')
    require(cases.hexdigest() == expected['cases_sha256'], f'case digest disagrees in {path.name}')
    require(cover.hexdigest() == expected['cover_sha256'], f'cover digest disagrees in {path.name}')


def run_script(script, arguments, log):
    with log.open('wb') as output:
        subprocess.run([sys.executable, '-I', str(ROOT / 'code' / script), *map(str, arguments)],
                       cwd=ROOT, stdout=output, check=True)


def replay(last):
    verify_manifest()
    published_a, published_b = compare(EVIDENCE / 'primary.jsonl', EVIDENCE / 'independent.jsonl', 52)
    stage1 = read_log(ROOT / 'data/frontier-49.jsonl', 49)
    for a, reference in stage1.items():
        for key in ('pairs', 'candidate_trees', 'product_attempts', 'cover_sha256'):
            require(reference[key] == published_a[a][key], f'Stage 1 {key} mismatch at a={a}')
    require(published_a[49]['search_nodes'] == stage1[49]['match_work'],
            'Stage 1 matcher work mismatch at a=49')
    with TemporaryDirectory(prefix='.p3s2-replay-', dir=ROOT) as temp:
        scratch = Path(temp)
        controls = scratch / 'controls.json'
        run_script('p3s2_controls.py', (), controls)
        require(json.loads(controls.read_text()) == json.loads((EVIDENCE / controls.name).read_text()),
                'control counts disagree')
        primary = scratch / 'primary.jsonl'
        independent = scratch / 'independent.jsonl'
        run_script('p3s2_primary.py', (49, last, scratch), primary)
        run_script('p3s2_independent.py', (49, last, '--output', scratch / 'independent'), independent)
        fresh_a, fresh_b = compare(primary, independent, last)
        for a in range(10, last+1):
            for fresh, published in ((fresh_a[a], published_a[a]), (fresh_b[a], published_b[a])):
                require(comparable(fresh) == comparable(published), f'published results differ at a={a}')
            if a >= 49:
                name = f'cases-{a}.jsonl.gz'
                verify_cases(scratch / name, fresh_a[a])
                verify_cases(scratch / 'independent' / name, fresh_b[a])
                verify_cases(EVIDENCE / name, fresh_a[a])
                print(f'a={a}: {fresh_a[a]["pairs"]:,} pairs, matching per-case logs, zero savings', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--last', type=int, choices=range(49, 53), default=52)
    args = parser.parse_args()
    replay(args.last)
