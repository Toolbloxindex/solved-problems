# Reproducibility Guide: `codegree-turan-k43-c53`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_codegree_k43.py
# Expected: 427f41de9d05369938db6128dc58ba9a4e016d31be6d549678c1ad108a2593e0

prlimit --as=235000000:235000000 -- python3 -I -B verify_codegree_k43.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_codegree_k43.py
```

Expected result:
- Exit code `0`, `30,602,063` exact integer/rational checks (exact Burnside orbit enumeration of all `1,295,600` unlabelled 7-vertex $K_4^{(3)}$-free 3-graphs / `6,328,684,392` labelled graphs and `497,783` unlabelled 7-vertex $C_5^{(3)}$-free 3-graphs / `2,342,442,087` labelled graphs; exact $L^\top D L$ PSD certification of `38` + `35` ordinary and codegree-weighted flag-algebra blocks; exact rational upper bounds `4197828327025049/8178470552215120 < 0.513278` and `674050423146576/1859625033914899 < 0.362466`), `0` failures (`~1m56s`, peak RSS `164 MiB`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
