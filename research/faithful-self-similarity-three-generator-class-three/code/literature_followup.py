#!/usr/bin/env python3
"""Look for exact prior grading/rank theorems and verify dependencies."""
import json
from urllib.parse import urlencode
from literature import fetch

for s in ['"nilpotent" "three generators" "grading"', 'nilpotent lie algebra 3-generated class three positive grading', 'which nilpotent groups are self-similar Olivier Mathieu', 'virtual endomorphisms of nilpotent groups Berlatto Sidki', 'intransitive self-similar groups Dantas Santos Sidki', 'three-generator torsion-free nilpotent class three self-similar']:
    try:
        url='https://api.openalex.org/works?'+urlencode({'search':s,'per_page':6,'select':'title,doi,publication_year,primary_location'})
        hits=json.loads(fetch(url))['results']
        for hit in hits:
            print(hit['publication_year'],hit['title'],hit['doi'],(hit.get('primary_location') or {}).get('landing_page_url'))
    except Exception as e: print('ERROR',repr(e))
for s in ['Virtual Endomorphisms of Nilpotent Groups Berlatto Sidki','Intransitive Self-similar Groups Dantas Santos Sidki', 'Gradings on Lie algebras systolic growth Cornulier', 'On a Class of Self-Similar Polycyclic Groups Dantas Sidki']:
    try:
        js=json.loads(fetch('https://api.crossref.org/works?'+urlencode({'query.bibliographic':s,'rows':3,'select':'title,DOI,issued,author'})))
        for x in js['message']['items']:
            print(x.get('title'),x.get('DOI'),x.get('issued'),[(a.get('given'),a.get('family')) for a in x.get('author',[])])
    except Exception as e: print('ERROR', repr(e))
