#!/usr/bin/env python3
import json, urllib.parse, urllib.request
queries=('missing Moore graph degree 57 automorphism order 275 orbit matrix',
         'Moore graph degree 57 order 11 central leaf orbit difference matrix',
         'missing Moore graph ramified fifth root rank leaf charts',
         'missing Moore graph 3250 automorphism cycle quotient spectral')
for q in queries:
    url='https://api.crossref.org/works?'+urllib.parse.urlencode({'query.bibliographic':q,'rows':7})
    print(url,flush=True)
    try:
        with urllib.request.urlopen(url,timeout=12) as response:
            print(response.status)
            for x in json.load(response)['message']['items']:
                print(x.get('DOI'),x.get('title'),[' '.join((a.get('given',''),a.get('family',''))) for a in x.get('author',[])])
    except Exception as e: print(type(e).__name__,str(e))
