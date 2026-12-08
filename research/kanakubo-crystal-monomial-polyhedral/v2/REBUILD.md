# Build the paper from source

Extract the source archive, then run `latexmk -lualatex -interaction=nonstopmode -halt-on-error kanakubo-crystal-monomial-polyhedral.tex` in the extracted directory. The source archive includes the generated bibliography and metadata used to build the paper. LuaLaTeX, BibTeX, Latin Modern and TikZ are required. The verification programs and their expected outputs are in the separate replay archive.

Article and documentation are CC BY 4.0. Verification code is Apache-2.0.
