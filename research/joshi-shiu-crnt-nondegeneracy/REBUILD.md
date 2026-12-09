# Build version 1.0

The source archive contains the manuscript, BibTeX bibliography, and the generated LaTeX inputs for this version. Extract it and build with LuaLaTeX, BibTeX and latexmk.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error joshi-shiu-crnt-nondegeneracy.tex
```

The companion replay archive provides the exact arithmetic checks. The article, source archive and replay archive share the version DOI printed in the paper.
