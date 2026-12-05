#!/usr/bin/env python3
"""Independent gluing enumerator for the last HS Prop. 3.7 case.

Uses Regina facet-pairing representatives and manifold/link checks, but
not GluingPermSearcher, purging, or any permutation symmetry reduction.
"""
from collections import Counter
from itertools import permutations, product
import regina

for n in range(1,4):
    stats=Counter(graphs=0, gluing_assignments=0, ball_candidates=0, admissible=0)
    sigs=set()
    def run(pairing,_autos):
        stats['graphs']+=1
        edges=[]
        for i in range(n):
            for f in range(4):
                d=pairing.dest(i,f); j,g=d.simp,d.facet
                if j<n and (i,f)<(j,g):
                    choices=[regina.Perm4(*p) for p in permutations(range(4)) if p[f]==g]
                    edges.append((i,f,j,choices))
        assert len(edges)==2*n-1
        for pp in product(*(x[-1] for x in edges)):
            stats['gluing_assignments']+=1
            t=regina.Triangulation3(); t.newTetrahedra(n)
            for (i,f,j,_),p in zip(edges,pp): t.tetrahedron(i).join(f,t.tetrahedron(j),p)
            if not (t.isValid() and t.isOrientable() and t.countBoundaryComponents()==1
                    and t.boundaryComponent(0).eulerChar()==2 and
                    all(v.isBoundary() for v in t.vertices())):
                continue
            stats['ball_candidates']+=1
            sigs.add(t.isoSig())
            if any(e.degree()<3 and not e.isBoundary() for e in t.edges()): continue
            stats['admissible']+=1
            s=2*sum(not e.isBoundary() for e in t.edges())+sum(
                {1:2,2:1}.get(e.degree(),0) for e in t.edges() if e.isBoundary())
            assert s>=8, t.isoSig()
    regina.FacetPairing3.findAllPairings(n,regina.BoolSet(True),2,run)
    print(n,dict(stats),len(sigs),flush=True)
