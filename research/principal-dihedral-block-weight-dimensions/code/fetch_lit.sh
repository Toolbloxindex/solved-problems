#!/usr/bin/env bash
# Public bibliographic lookups only; no posting. Run from campaign directory.
set -eu
mkdir -p data/refs
fetch(){ printf '%s\t%s\t' "$1" "$2"; curl -g -LsS --max-time 16 -w '%{http_code}\t%{size_download}\n' "$2" -o "data/refs/$1" || :; }
query(){ printf '%s\t%s\t' "$1" "$2"; curl -LsSG --max-time 18 -w '%{http_code}\t%{size_download}\n' 'https://export.arxiv.org/api/query' --data-urlencode "search_query=$2" --data-urlencode 'max_results=35' -o "data/refs/$1" || :; }
recent='submittedDate:[202401010000 TO 202612052359]'
query hl.xml 'id:2611.05271'
query awrecent.xml "all:\"Alperin weight\" AND $recent"
query dimrecent.xml "(all:\"Alperin weight\" OR all:\"Alperin's weight\") AND (all:dimension OR all:degrees) AND $recent"
query dihrecent.xml "(all:\"Alperin weight\" OR all:\"Alperin's weight\") AND (all:dihedral OR all:PSL OR all:semidihedral) AND $recent"
query psldec.xml 'all:"decomposition numbers" AND (all:PSL OR all:dihedral)'
query recentcit.xml 'id:2512.15243 OR id:2509.13673 OR id:2604.06166'
fetch burkhardt-query.json 'https://api.crossref.org/works?query.bibliographic=Richard+Burkhardt+Die+Zerlegungsmatrizen+der+Gruppen+PSL%282%2C+p%5Ef%29&rows=4'
fetch malle-rizo.pdf 'https://msp.org/pjm/2025/336-2/pjm-v336-n2-p09-p.pdf'
fetch malle-rizo.html 'https://doi.org/10.2140/pjm.2025.336.367'
fetch linckelmann.json 'https://api.crossref.org/works/10.1142/S0219498827500952'
for i in 'A5 A5' 'L3(2) L3(2)' 'A6 A6' 'L2(17) L2(17)' 'S3 S3'; do read -r d f <<< "$i"; fetch "$f-mod2.pdf" "https://www.math.rwth-aachen.de/~MOC/decomposition/tex/$d/${f}mod2.pdf"; done
