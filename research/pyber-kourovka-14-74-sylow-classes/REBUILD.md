# Rebuild the paper

Extract the source archive, then run `latexmk -lualatex -interaction=nonstopmode -halt-on-error paper.tex`. The archive contains the manuscript, the generated title and metadata macros, the verified BibTeX file, and the article preamble. The companion verification archive contains the Python sources, expected outputs, and their SHA-256 manifest.
