# Build the paper

Extract the source archive in a clean directory. Compile the article using LuaLaTeX, BibTeX, latexmk and the included template, metadata definitions and verified bibliography.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error chapuy-brownian-voronoi-dirichlet.tex
```

The paper gives the version DOI, replay archive SHA-256, claim status, AI disclosure and licenses. The replay archive includes its own extraction and verification instructions.
