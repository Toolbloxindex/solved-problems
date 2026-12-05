#!/usr/bin/env python3
"""Bounded read-only requests to public bibliographic indices; no credentials."""
import json
from urllib.parse import urlencode
from urllib.request import urlopen, Request
import xml.etree.ElementTree as ET

ns = {'a':'http://www.w3.org/2005/Atom', 'o':'http://a9.com/-/spec/opensearch/1.1/'}

def fetch(url):
    print('GET', url, flush=True)
    with urlopen(Request(url, headers={'User-Agent':'Mathematics literature verification (read only)'}), timeout=10) as f:
        print('HTTP',f.status)
        return f.read(6_000_000)

def arxiv(q):
    root = ET.fromstring(fetch('https://export.arxiv.org/api/query?'+urlencode({'search_query':q,'max_results':25,'sortBy':'submittedDate','sortOrder':'descending'})))
    print('TOTAL', root.findtext('o:totalResults', namespaces=ns))
    for x in root.findall('a:entry', ns):
        print(x.findtext('a:id',namespaces=ns), ' '.join(x.findtext('a:title',namespaces=ns).split()), '; '.join(a.findtext('a:name', namespaces=ns) for a in x.findall('a:author', ns)))

def crossref(q):
    j=json.loads(fetch('https://api.crossref.org/works?'+urlencode({'query.bibliographic':q,'filter':'from-pub-date:2024-01-01,until-pub-date:2026-12-05','rows':8,'select':'DOI,title,author,issued'})))
    for x in j['message']['items']:
        print(x['DOI'],x.get('issued'), x.get('title'), [(a.get('given'),a.get('family')) for a in x.get('author',[])])

if __name__ == "__main__":
    checks=[]
    for s in ['all:"self-similar" AND all:"nilpotent groups"','all:"contractable" AND all:"nilpotent"','all:"three-generated" AND all:"nilpotent"','au:Berlatto AND all:"self-similar"','au:Dantas AND all:"self-similar"','ti:"intransitive self-similar groups"']:
        checks.append((arxiv,s if s.startswith('ti:') else '('+s+') AND submittedDate:[202401010000 TO 202612052359]'))
    for s in ['three generated torsion free nilpotent groups class three self-similar Berlatto Santos Dantas Sidki','positive gradings three generated 3-step nilpotent Lie algebras','Kourovka 21.42 self-similar three-generator nilpotent']:
        checks.append((crossref,s))
    for fn,q in checks:
        try: fn(q)
        except Exception as e: print('ERROR',repr(e))
