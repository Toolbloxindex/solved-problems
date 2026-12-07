# Finite checks for the planar boundary-palette proof

Run `sh replay.sh` at the root of the unpacked replay archive with Python 3.14. The script checks the archive's per-file digests, reproduces `data/stage2-replay.json` byte for byte and validates the stored full coloring and all 311 vertex deletions independently.

The JSON records the setup and counts for 1,504,926 finite triangle cases, 6,048 boundary rows across two patches and 24 assignments on the 311-vertex triangulation. The core comes from Maryam Mirzakhani's 63-vertex example. The replay transcribes the embedding and four-lists from Marija Jovanović's redrawing. [Mirzakhani, p. 17](https://rucinski.home.amu.edu.pl/GT/Mirzhakhani.pdf#page=3) · [Jovanović, Figure 2.2.5](https://matematika.pmf.uns.ac.rs/wp-content/uploads/2024/10/MarijaJovanovic.pdf#page=49)

The general theorem has a written proof with independent machine review. These computations check finite examples and parts of the induction. Lean verification and human expert review are pending. OpenAI Codex wrote the proof, code and exposition. Gemini 4 Neon independently reviewed the proof and ran separate computations on the multigraph reductions and example.

Text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
