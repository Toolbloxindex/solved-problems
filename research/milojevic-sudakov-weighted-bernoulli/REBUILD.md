# Build the paper

Extract the source archive, with the supplied generated metadata and bibliography in the same directory as the manuscript. Run:

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error -file-line-error milojevic-sudakov-weighted-bernoulli.tex
```

The resulting PDF has the same mathematical content as the preprint. PDF container timestamps can differ between builds. The separate replay archive contains the verification script and its expected output.
