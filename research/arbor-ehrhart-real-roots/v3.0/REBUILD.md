# Build the paper from source

Extract the source archive and run the following command from its root. The source archive includes the generated metadata and verified bibliography used in the published PDF.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error -file-line-error arbor-ehrhart-real-roots.tex
```

The paper records the SHA-256 of the companion arithmetic replay and lists its verification commands. The PDF build requires LuaLaTeX, BibTeX, latexmk and the TeX packages named in the source files.
