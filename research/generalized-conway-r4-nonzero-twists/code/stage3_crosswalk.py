"""Reconcile the archived smooth frontier with the latest sources checked."""

from collections import Counter
import csv
import hashlib
import io
import json
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / ".scratch/stage3-sources"
P2 = ROOT.parent / "p2-slice-ribbon"
DAI = P2 / ".scratch/dai-2026-supporting.zip"
KNOTINFO = P2 / ".scratch/knotinfo-2026.12.2.whl"


def matching_members(archive, suffix, names, name_column, fields, delimiter=","):
    matches = {}
    with ZipFile(archive) as packed:
        (member,) = [path for path in packed.namelist() if path.endswith(suffix)]
        with io.TextIOWrapper(packed.open(member), encoding="utf-8-sig", newline="") as handle:
            for row in csv.DictReader(handle, delimiter=delimiter):
                name = row[name_column]
                if name in names:
                    assert name not in matches
                    matches[name] = {field: row[field] for field in fields}
    assert matches.keys() == names
    return matches


def main():
    frozen = ROOT / "data/frontier-crosswalk.csv"
    with frozen.open(newline="") as handle:
        rows = list(csv.DictReader(handle))
    assert len(rows) == len({row["name"] for row in rows}) == 11679
    counts = Counter(row["crosswalk_smooth"] for row in rows)
    archived_open = [row for row in rows if row["archive_smooth"] == "0"]
    assert len(archived_open) == 11383 and counts["non_slice_archive"] == 296
    named_updates = {row["name"]: row["source_update"] for row in archived_open if row["source_update"]}
    sano_path = SOURCES / "sano.html"
    sano = sano_path.read_text()
    theorems = re.findall(r'id="Thmmainthm3\.p1\.m\d+"[^>]+alttext="([^"]+)"', sano)
    labels = [re.search(r"(K15n|(?:17|18|19)nh)_\{(\d+)\}", value) for value in theorems]
    from_table = {f"{m[1]}{'_' if m[1].endswith('nh') else ''}{m[2]}" for m in labels if m}
    assert from_table == {name for name, source in named_updates.items() if source == "Sano-v1"}
    assert len(from_table) == 29
    conway = json.loads((P2 / "data/conway-crosswalk.json").read_text())["results"]
    matches = {hit["name"] for case in conway if case["r"] == 2 for hit in case["matches"]
               if hit["archive_slice"] == 0}
    assert matches == {"17nh_0004389", "19nh_000007003"} and matches <= named_updates.keys()
    control = next(case for case in conway if (case["r"], case["n"]) == (4, 1))
    assert [hit["name"] for hit in control["matches"]] == ["19nh_002042676"]
    assert counts["non_slice"] == 31 and counts["slice_ribbon_open"] == 1
    assert counts["claim_non_slice_exclude"] == 1 and counts["open_in_crosswalk"] == 11350

    low = {c: {row["name"] for row in archived_open if int(row["crossings"]) == c} for c in (13, 14)}
    assert tuple(map(len, low.values())) == (6, 10)
    knotinfo_names = {re.sub(r"^K(13n)", r"\1_", name) for name in low[13]}
    knotinfo = matching_members(KNOTINFO, "/knotinfo_data_complete.csv", knotinfo_names, "name",
                                ("smooth_four_genus", "smooth_4d_crosscap_number", "ribbon"), "|")
    assert all(v["smooth_four_genus"].replace(" ", "") == "[0,1]" for v in knotinfo.values())
    dai = matching_members(DAI, "/knots14_final_with_band_paths.csv", low[14], "Name",
                           ("Genus-4D", "Ribbon Genus-4D"))
    assert all(v["Genus-4D"] == "[0;1]" for v in dai.values())

    lee_names = ("linking_genus.json", "rank1_ls14.json", "rank1_dinv_ls14.json")
    genus13, linking14, d_invariants14 = [json.loads((SOURCES / file).read_text()) for file in lee_names]
    lee13 = {k: genus13[k]["h_witt"] for k in sorted(knotinfo_names)}
    lee14 = {k: {"h_witt": linking14[k]["h_witt"],
                 "alternating_correction_term_obstruction": d_invariants14.get(k, {}).get("obstructed")}
             for k in sorted(low[14])}
    assert all(v == 0 for v in lee13.values())
    assert all(v["h_witt"] == 0 and v["alternating_correction_term_obstruction"] is None
               for v in lee14.values())
    lee_paper = SOURCES / "lee.html"
    lee_upper = lee_paper.read_text()
    named_13 = {name for name in knotinfo_names
                if re.search(rf"13\s*n\s*_?\s*\{{?{name.split('_')[1]}(?!\d)", lee_upper)}
    assert not named_13

    source_files = [frozen, sano_path, lee_paper, DAI, KNOTINFO,
                    P2 / "data/conway-crosswalk.json", *(SOURCES / name for name in lee_names)]
    hashes = {}
    for path in source_files:
        with path.open("rb") as handle:
            hashes[path.name] = hashlib.file_digest(handle, "sha256").hexdigest()
    print(json.dumps({
        "archive_rows": len(rows), "archive_smooth_open": len(archived_open),
        "counts": counts, "named_updates": named_updates,
        "unresolved_by_checked_sources": counts["open_in_crosswalk"] + counts["claim_non_slice_exclude"],
        "knotinfo_2026_12_2_13_crossing": knotinfo, "dai_v1_14_crossing": dai,
        "lee_v1_13_crossing_h_witt": lee13, "lee_v1_14_crossing_lower_bound_fields": lee14,
        "lee_repository_commit": "cb93840dac74c43be72763978295a88c88941647",
        "input_sha256": hashes,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
