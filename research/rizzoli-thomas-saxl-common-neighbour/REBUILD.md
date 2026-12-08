# Build the article

Unpack the LaTeX source archive. Use LuaLaTeX with Latin Modern, the AMS
packages and TikZ, plus BibTeX and latexmk. The rendered metadata macros
and checked bibliography are supplied with the manuscript.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error rizzoli-thomas-saxl-common-neighbour.tex
```

The version DOI and replay archive digest are in the article. The PDF
from Zenodo is the reference file for byte comparisons. A local
recompilation can produce a different PDF trailer identifier.
