# Smooth generators of continuous one-parameter diffeomorphism groups

A compact-open continuous one-parameter group of smooth self-diffeomorphisms of a compact, Hausdorff, second-countable smooth manifold without boundary has a smooth generating vector field. Every orbit is a global integral curve of that field.

This is the one-parameter case of classical regularity for differentiable transformation groups. [Bochner and Montgomery](https://doi.org/10.2307/1969226) give the general transformation-group context. The Lean proof derives the smoothness required for the generator from the compact-open continuity of the action, using Baire-category arguments and local averaging. The formal statement gives the generator as a smooth section of the tangent bundle and states the orbit conclusion as an integral-curve property.

[Original problem](https://mathoverflow.net/questions/512153) · [Audited source and proof](https://github.com/Toolbloxindex/solved-problems/tree/fa65cbfce5e8753f6246a777a95ad0ad3e20a959/results/mo-512153)

The comparator checks `OMA.solution` against the exact audited proposition. The pinned release records the checker and SHA-256 digests of the original files. The adapted project carries the upstream copyright and licence notices in `UPSTREAM-NOTICE.txt` and `UPSTREAM-LICENSE.txt`. The port is AI-assisted.

Build with `lake build`.
