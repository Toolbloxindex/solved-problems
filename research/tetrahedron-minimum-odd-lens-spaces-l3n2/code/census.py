#!/usr/bin/env python3
"""Census control and independent finite check of HS Prop 3.7, pp. 26–27."""
import argparse
from collections import Counter
import json
import resource
import time
import regina


def run(n, boundary):
    start = time.process_time()
    stats = Counter(pairings=0, gluings=0, valid=0, one_vertex=0)
    hits = []

    def process(g):
        stats['gluings'] += 1
        t = g.triangulate()
        if not (t.isValid() and t.isOrientable() and t.isConnected()):
            return
        stats['valid'] += 1
        if boundary:
            if t.countBoundaryComponents() != 1 or t.countBoundaryTriangles() != 2:
                return
            if t.boundaryComponent(0).eulerChar() != 2:
                return
            if any(not v.isBoundary() for v in t.vertices()):
                return
            if any(e.degree() < 3 and not e.isBoundary() for e in t.edges()):
                return
            d = Counter(e.degree() for e in t.edges() if e.isBoundary())
            ei = sum(not e.isBoundary() for e in t.edges())
            assert ei == n
            assert 2*ei+2*d[1]+d[2] >= 8, t.isoSig()
            hits.append(dict(sig=t.isoSig(), ei=ei, d1=d[1], d2=d[2]))
        elif t.isClosed() and t.countVertices() == 1:
            stats['one_vertex'] += 1
            h = t.homology()
            if not h.rank() and h.countInvariantFactors() == 1:
                p = int(str(h.invariantFactor(0)))
                if p in (15,33):
                    st = regina.StandardTriangulation.recognise(t)
                    hits.append(dict(sig=t.isoSig(), p=p, standard=st.name() if st else None,
                                     group=t.fundamentalGroup().str()))

    def pairing(p, autos):
        stats['pairings'] += 1
        regina.GluingPermSearcher3.findAllPerms(p, autos, True, True,
                                              regina.Flags_CensusPurge(), process)

    regina.FacetPairing3.findAllPairings(n, regina.BoolSet(boundary),
                                      2 if boundary else 0, pairing)
    assert len(hits) == len(set(h['sig'] for h in hits))
    if not boundary and n < 6:
        assert not any(h["standard"] == "L(15,2)" for h in hits)
    return dict(n=n, boundary=boundary, stats=stats, hits=sorted(hits,key=lambda h:h['sig']),
                cpu_s=round(time.process_time()-start,6),
                peak_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--boundary',action='store_true')
    ap.add_argument('n',nargs='+',type=int)
    args = ap.parse_args()
    for n in args.n:
        print(json.dumps(run(n,args.boundary),sort_keys=True),flush=True)
