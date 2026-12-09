# Rebuild the paper

From the extracted source directory, run the following command using LuaLaTeX, latexmk and BibTeX. The archive contains the manuscript, its bibliography and the generated LaTeX inputs.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error herr-rehn-schurmann-core-points.tex
```
