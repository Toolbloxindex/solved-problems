# Finite checks for outer parallel volumes

The proofs of the two theorems are in the paper. These computations check finite examples and the two literature controls. They use the Python standard library. The parallel-volume comparisons use integers and fractions, with floating-point evaluation in the disk control.

From the extracted replay archive, run

```sh
sha256sum -c SHA256SUMS
python3 -B code/run_probe.py | cmp - data/probe.json
```

The recorded check used CPython 3.14. A successful replay produces exactly the saved JSON, with 476 fixed-radius comparisons for 15 polytopal clouds and 11 for a collinear three-dimensional ball dilation. The exact coefficient data give the tail-curvature checks for those finite examples. `python3 -B code/run_probe.py --benchmark` repeats the optional timing experiment. The times vary by run and machine.

The original computations were developed with OpenAI Codex (GPT-6, session model variant undisclosed) and replayed in the independent Gemini 4 Neon review. Text is licensed CC BY 4.0. Code is licensed Apache-2.0.
