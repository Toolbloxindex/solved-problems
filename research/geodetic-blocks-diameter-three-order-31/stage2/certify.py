"""Package two complete runs and replay their deterministic shard records."""

import argparse
import gzip
from functools import cache
import hashlib
import io
import json
import subprocess
import sys
import tarfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'code'))
from audit import rooted_counts  # noqa: E402

METHODS = {'primary': ('search', 'centered-fast-audit'),
           'independent': ('partition', 'audit')}


@cache
def branch_signature(tail):
    stars = tail.split('2')
    assert stars[0] == '' and all(not star.strip('3') for star in stars[1:])
    return tuple(sorted(map(len, stars[1:])))


def load_audits(folder, allow_interrupted=False):
    """Check the exact height-three domain and terminal summaries."""
    signatures = set()
    seen_shards = set()
    scope = None
    runs = []
    interrupted = []
    for shard_path in sorted(folder.glob('*.tsv')):
        fields = shard_path.with_suffix('.time').read_text().splitlines()[-1].split('\t')
        assert fields[0] == 'guard' and len(fields) >= 7
        status, cpu, wall, rss = int(fields[1]), float(fields[2]), float(fields[3]), int(fields[4])
        if status != 0:
            assert allow_interrupted
            interrupted.append(dict(file=shard_path.name, status=status, cpu=cpu, wall=wall,
                                    reason=fields[6]))
            continue
        assert cpu >= 0 and wall >= 0 and rss > 0
        with shard_path.open(encoding='ascii') as handle:
            index = count = nodes = leaves = matches = 0
            # The done row is always last. Tree IDs are checked once its shard
            # number and modulus are known, using the expected filename.
            order_label, shard_label = shard_path.stem.split('-')
            root_order, shard_id = int(order_label.removeprefix('n')), int(shard_label)
            for row in handle:
                kind, *data = row.rstrip('\n').split('\t')
                if kind == 'done':
                    break
                assert kind == 'tree' and len(data) == 5
                tree_id, depths, visited, finalists, found = data
                if count == 0:
                    assert int(tree_id) == shard_id
                elif count == 1:
                    index = int(tree_id) - shard_id
                    assert index > 0
                assert int(tree_id) == shard_id + index * count
                assert len(depths) == root_order
                branches = depths.split('1')
                assert branches[0] == '0' and '3' in depths
                assert 3 <= len(branches) - 1 <= (root_order - 2) // 2
                signature = tuple(sorted(branch_signature(branch) for branch in branches[1:]))
                assert signature not in signatures
                signatures.add(signature)
                visited, finalists, found = int(visited), int(finalists), int(found)
                assert visited > 0 and visited % 2 == 1 and 0 <= found <= finalists <= (visited + 1) // 2
                nodes += visited
                leaves += finalists
                matches += found
                count += 1
            assert kind == 'done' and not handle.read() and len(data) == 14
        n, h, lo, hi, root, s, partitions, trees, seen, visited, finalists, found, classes = map(int, data[:-1])
        new_scope = (n, h, lo, hi, root, partitions, trees)
        if scope is None:
            scope = new_scope
            assert (h, lo, hi, root) == (3, 3, n - 1, 0)
            assert rooted_counts(n, h, lo, hi, root) == trees
        assert new_scope == scope and n == root_order and shard_id == s
        assert 0 <= s < partitions and s not in seen_shards
        assert count <= 1 or index == partitions
        assert count == len(range(s, trees, partitions))
        assert (count, nodes, leaves, matches, classes) == (seen, visited, finalists, found, 0)
        seen_shards.add(s)
        runs.append(dict(shard=s, roots=count, nodes=nodes, leaves=leaves, matches=matches,
                         cpu=cpu, wall=wall, rss_kib=rss))
    assert scope is not None
    return scope, runs, interrupted


def digest(data):
    return hashlib.sha256(data).hexdigest()


def stable(data):
    body, last = data.rstrip(b'\n').rsplit(b'\n', 1)
    assert last.startswith(b'done\t')
    return body + b'\n' + last.rsplit(b'\t', 1)[0] + b'\n'


def pack_run(folder, destination, n, method, allow_interrupted=False):
    scope, runs, interrupted = load_audits(folder, allow_interrupted)
    expected_scope = (n, 3, 3, n - 1, 0)
    assert scope[:5] == expected_scope
    full = sorted(row['shard'] for row in runs) == list(range(scope[5]))
    assert allow_interrupted or (full and sum(row['roots'] for row in runs) == scope[6])
    assert not any(row['matches'] for row in runs)

    files = {}
    archive_path = destination / f'{method}{n}.tar.gz'
    with archive_path.open('wb') as raw, gzip.GzipFile(filename='', mode='wb', fileobj=raw,
                                                      mtime=0, compresslevel=3) as compressed:
        with tarfile.open(fileobj=compressed, mode='w') as archive:
            completed = {f'n{n}-{run["shard"]:04d}': run for run in runs}
            for path in sorted(folder.iterdir()):
                if path.suffix not in {'.tsv', '.time'}:
                    continue
                data = path.read_bytes()
                files[path.name] = digest(data)
                member = tarfile.TarInfo(path.name)
                member.size = len(data)
                archive.addfile(member, io.BytesIO(data))
                if path.suffix == '.tsv' and path.stem in completed:
                    completed[path.stem]['deterministic_sha256'] = digest(stable(data))
    return dict(scope=scope, archive=archive_path.name, files=files, runs=runs,
                totals={key: sum(row[key] for row in runs) for key in ('roots', 'nodes', 'leaves', 'matches', 'cpu')},
                max_rss_kib=max(row['rss_kib'] for row in runs), full=full,
                interrupted=interrupted)


def pack(args):
    folder = args.directory
    records = {method: pack_run(args.work / f'{method}{args.order}', folder, args.order, method,
                                args.frontier and method == 'independent') for method in METHODS}
    assert records['primary']['scope'] == records['independent']['scope']
    result = folder / f'{"frontier" if args.frontier else "census"}{args.order}.json'
    result.write_text(json.dumps(records, indent=2) + '\n')
    for key, record in records.items():
        print(key, record['totals'], flush=True)


def check(args):
    folder = args.directory
    n = args.order
    result = folder / f'{"frontier" if args.frontier else "census"}{n}.json'
    for method, record in json.loads(result.read_text()).items():
        # For a full domain check, extract each archive into its own directory
        # and reload canonical root codes and the independent coefficient count.
        extracted = args.work / f'check-{method}{n}'
        extracted.mkdir(parents=True, exist_ok=True)
        with tarfile.open(folder / record['archive'], 'r:gz') as archive:
            names = archive.getnames()
            assert len(names) == len(record['files']) and set(names) == set(record['files'])
            for member in archive:
                assert member.isfile() and member.name == Path(member.name).name
                data = archive.extractfile(member).read()
                assert digest(data) == record['files'][member.name]
                (extracted / member.name).write_bytes(data)
        scope, runs, interrupted = load_audits(extracted, args.frontier and method == 'independent')
        assert list(scope) == record['scope'] and interrupted == record.get('interrupted', [])
        for run in runs:
            path = extracted / f'n{n}-{run["shard"]:04d}.tsv'
            run['deterministic_sha256'] = digest(stable(path.read_bytes()))
        assert runs == record['runs']
        full = sorted(row['shard'] for row in runs) == list(range(scope[5]))
        assert record.get('full', True) == full and (args.frontier or full)
        assert record['totals'] == {
            key: sum(row[key] for row in runs)
            for key in ('roots', 'nodes', 'leaves', 'matches', 'cpu')
        }
        assert record['max_rss_kib'] == max(row['rss_kib'] for row in runs)
        assert all(not row['matches'] for row in runs)
        if args.replay:
            binary, mode = METHODS[method]
            for run in record['runs']:
                shard = run['shard']
                edge_shards = {record['runs'][0]['shard'], record['runs'][-1]['shard']}
                if args.replay == 'sample' and shard not in edge_shards:
                    continue
                command = ['nice', '-n', '10', str(args.work / binary), str(n), '3', '3',
                           str(n - 1), '0', str(shard), str(scope[5]), mode]
                result = subprocess.check_output(command)
                assert digest(stable(result)) == run['deterministic_sha256']
                print(f'{method} order {n} shard {shard}: replay matched', flush=True)
        covered = sum(row['roots'] for row in runs)
        print(f'{method} order {n}: {covered} of {scope[6]} root shapes, '
              f'{len(runs)} of {scope[5]} shards, zero matches in completed shards', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('pack', 'check'))
    parser.add_argument('order', type=int)
    parser.add_argument('--directory', type=Path, default=Path('stage2'))
    parser.add_argument('--work', type=Path, default=Path('.scratch'))
    parser.add_argument('--replay', choices=('sample', 'all'))
    parser.add_argument('--frontier', action='store_true', help='allow incomplete independent coverage')
    args = parser.parse_args()
    {'pack': pack, 'check': check}[args.action](args)


if __name__ == '__main__':
    main()
