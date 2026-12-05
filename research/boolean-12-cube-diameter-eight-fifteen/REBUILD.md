# Rebuild the research article

Extract the LuaLaTeX source archive. In that directory run `nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error paper.tex`. The source uses LuaLaTeX, BibTeX, Latin Modern and standard LaTeX packages. `references.bib` is the input bibliography and `paper-verified-refs.bib` is the generated bibliography with verified identifiers. The published PDF SHA-256 is available in the release metadata and the accepted certificate archive has its own hash in the article. The PDF build system can introduce timestamp and toolchain differences.

The companion sources and certificates archive includes the mathematical review and independent replay. Article text and PDF are licensed CC BY 4.0. Original code is Apache-2.0. DRAT-trim retains its MIT notice.
