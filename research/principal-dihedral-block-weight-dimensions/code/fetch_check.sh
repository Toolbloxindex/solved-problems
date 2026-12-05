#!/usr/bin/env bash
set -eu
mkdir -p data/refs
get(){ printf '%s\t%s\t' "$1" "$2"; curl -g -LsS --max-time 12 -w '%{http_code}\t%{size_download}\n' "$2" -o "data/refs/$1" || :; }
query(){ local host=$1 name=$2; shift 2; printf '%s\t%s\t' "$name" "$*"; curl -LsSG --max-time 15 -w '%{http_code}\t%{size_download}\n' "$host" "$@" -o "data/refs/$name" || :; }
for term in 'dimension-decreasing Alperin weight dihedral PSL' 'Alperin weight bijections and dimensions' 'principal dihedral Alperin weight projective simple dimension'; do
  query 'https://api.crossref.org/works' "cross-$(echo "$term"|cut -c1-8|tr ' ' '-')-search.json" --data-urlencode "query.bibliographic=$term" --data-urlencode 'filter=from-pub-date:2024-01-01,until-pub-date:2026-12-05' --data 'rows=10'
done
query 'https://api.openalex.org/works' openalex-search.json --data-urlencode 'search=Alperin weight bijections dimensions dihedral' --data-urlencode 'filter=from_publication_date:2024-01-01,to_publication_date:2026-12-05' --data 'per-page=10'
query 'https://export.arxiv.org/api/query' arxiv-words.xml --data-urlencode 'search_query=(ti:Alperin OR abs:Alperin) AND (abs:dimension OR abs:dihedral OR abs:PSL OR abs:semidihedral OR abs:degrees) AND submittedDate:[202401010000 TO 202612052359]' --data 'max_results=40'
get ngt.html 'https://www.sciencedirect.com/book/9780125136600/representations-of-finite-groups'
get craven.html 'https://www.ams.org/journals/tran/2012-364-11/S0002-9947-2012-05580-2/'
get alperin.html 'https://doi.org/10.1090/pspum/047.1/933421'
get hlsimilar.html 'https://doi.org/10.1016/j.aim.2026.111029'
get klpub.html 'https://doi.org/10.1007/s00209-019-02301-0'
get erdpubl.html 'https://doi.org/10.1080/00927877708822186'
get bt.html 'https://arxiv.org/abs/2507.20314v1'
