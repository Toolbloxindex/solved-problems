# Rebuild the preprint

Extract the source archive. Compile the article using LuaLaTeX and BibTeX with the supplied generated metadata and bibliography.

    latexmk -lualatex -interaction=nonstopmode -halt-on-error alfran-simpson-tuffley-hypercube-edge-slide-connectivity.tex

The replay archive is a separate companion download. Its SHA-256 is printed in the article. The PDF carries the paper's version DOI and citation details.
