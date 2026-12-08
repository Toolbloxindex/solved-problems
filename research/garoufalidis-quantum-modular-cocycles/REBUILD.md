# Build the paper

The source archive contains the manuscript, BibTeX references and generated article template inputs. Run LuaLaTeX and BibTeX through latexmk in the extracted directory.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error garoufalidis-quantum-modular-cocycles.tex
```

See the separate verification archive for Python replays. The mathematical article is self-contained with the cited sources.
