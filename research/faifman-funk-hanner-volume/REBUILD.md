# Build the article from source

Extract the source archive, then run the following command using LuaLaTeX, BibTeX and latexmk.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error faifman-funk-hanner-volume.tex
```

The archive contains the manuscript, the verified bibliography used in the build, the original bibliography, the LaTeX template and the metadata macros. The companion replay archive contains the code, exact coefficient checks and reproduced outputs.
