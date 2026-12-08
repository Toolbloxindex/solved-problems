# Rebuild the paper

The source archive contains the manuscript, the bibliography and the generated files used by the article template. From its extracted directory, run the following command using LuaLaTeX, latexmk and BibTeX. The preprint has a DOI citation in its back matter.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error chen-larson-strata-tautological-relations.tex
```

The text and PDF are licensed under CC BY 4.0 and the replay code under Apache-2.0.
