"""Rejoin the Dunfield–Gong archive with the live Sano and KnotInfo snapshots."""

from collections import Counter
from hashlib import file_digest
import csv
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'code'))
from stage3_crosswalk import DAI, KNOTINFO, P2, matching_members
from stage5_verify import check_n_friend_join

ARCHIVE = P2 / '.scratch/plausibly_slice_V1/data/plausibly_unknown.csv'
P2_CONWAY = P2 / 'data/conway-crosswalk.json'
FRONTIER = ROOT / 'data/frontier-crosswalk.csv'
SANO = ROOT / '.scratch/sano.html'
KNOTINFO_METADATA = ROOT / '.scratch/knotinfo-latest.json'


def main():
    with ARCHIVE.open(newline='') as stream:
        raw = {row['name']: (row['num_cross'], row['slice'], row['ribbon'], row['top_slice'])
               for row in csv.DictReader(stream)}
    with FRONTIER.open(newline='') as stream:
        frozen = {row['name']: row for row in csv.DictReader(stream)}
    assert len(raw) == 11679 and raw.keys() == frozen.keys()
    for name, row in frozen.items():
        assert raw[name] == tuple(row[k] for k in ('crossings', 'archive_smooth',
                                                    'archive_ribbon', 'archive_topological'))
    smooth_unknown = {name for name, (_, status, *_) in raw.items() if status == '0'}
    assert len(smooth_unknown) == 11383

    equations = re.findall(r'id="Thmmainthm3\.p1\.m\d+"[^>]+alttext="([^"]+)"', SANO.read_text())
    labels = [re.search(r'(K15n|(?:17|18|19)nh)_\{(\d+)\}', equation) for equation in equations]
    sano = {f"{m[1]}{'_' if m[1].endswith('nh') else ''}{m[2]}" for m in labels if m}
    assert len(sano) == 29 and sano <= smooth_unknown
    r2 = {hit['name'] for case in json.loads(P2_CONWAY.read_text())['results'] if case['r'] == 2
          for hit in case['matches'] if hit['archive_slice'] == 0}
    assert r2 == {'17nh_0004389', '19nh_000007003'} and r2 <= smooth_unknown-sano
    oliveira_smith = {'18nh_00000601'}
    provisional = {'17nh_0010647'}
    unresolved = smooth_unknown - sano - r2 - oliveira_smith
    assert len(unresolved) == 11351 and provisional <= unresolved
    assert {name for name, row in frozen.items() if row['crosswalk_smooth'] == 'open_in_crosswalk'} == unresolved-provisional
    assert check_n_friend_join() == 15

    low = {c: {name for name in unresolved if int(raw[name][0]) == c} for c in (13, 14)}
    assert tuple(map(len, low.values())) == (6, 10)
    version = json.loads(KNOTINFO_METADATA.read_text())['info']['version']
    assert version == '2026.12.2' and version in KNOTINFO.name
    knotinfo = matching_members(KNOTINFO, '/knotinfo_data_complete.csv',
                                {name.replace('K13n', '13n_') for name in low[13]}, 'name',
                                ('smooth_four_genus',), '|')
    dai = matching_members(DAI, '/knots14_final_with_band_paths.csv', low[14], 'Name', ('Genus-4D',))
    assert all(row['smooth_four_genus'].replace(' ', '') == '[0,1]' for row in knotinfo.values())
    assert all(row['Genus-4D'] == '[0;1]' for row in dai.values())

    hashes = {}
    for path in (ARCHIVE, FRONTIER, SANO, P2_CONWAY, KNOTINFO, KNOTINFO_METADATA, DAI):
        with path.open('rb') as stream:
            hashes[path.name] = file_digest(stream, 'sha256').hexdigest()
    print(json.dumps(dict(archive_rows=len(raw), archive_counts=dict(Counter(row[1] for row in raw.values())),
                          sano_v1=sorted(sano), golla_pinzon_caicedo_r2=sorted(r2),
                          oliveira_smith_slice_ordinary_ribbon_open=sorted(oliveira_smith),
                          unresolved=len(unresolved), unresolved_excluding_provisional=len(unresolved-provisional),
                          provisional=sorted(provisional), knotinfo_version=version, knotinfo=knotinfo,
                          dai=dai, matched_n_friend_already_non_slice=15, input_sha256=hashes), indent=2))


if __name__ == '__main__':
    main()
