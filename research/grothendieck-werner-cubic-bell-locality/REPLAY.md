# Verification Replay Record

## Environment & Entry Point

- Entry point: `bash verify/replay.sh`
- Requirements: Python 3.10+ standard library only (zero floating-point operations, zero external solvers, `ulimit -v 1600000`)
- Bundle size (`verify/`): ~1.03 MB total (including six freshly generated integer tables and two independent exact-arithmetic verifiers)

## Stages Executed by `bash verify/replay.sh`

1. **Primary exact certificate suite (`verify/certificate/verify.py`):**
   - Calls `sphere.py` (order-3 Legendre recurrences through `N = 851`, `M_0 = 6,000,000`), `hopf.py` (order-4 Hopf-coordinate Jacobi recurrences through `N = 381`, `M_0 = 2,000,000`), `cubic.py` (4 `Pi_3 = 0` families + `935` angle boxes in `faces.txt`), and `povm.py` (south cap + `32` transfer sectors across `216` height intervals in `caps.txt`).
   - Observed replay: exit `0`, `177.9 s` (`2m 56s`), single-process peak RSS `87 MiB`, `0` float operations (`69,021` audited `/` operations in `cubic.py`/`povm.py` strictly `Fraction`).
   - Certified directed bounds (in units of `10^{-12}`):
     - Order 3: `691975720766`, `584646`, `747945`, `691974388176` (`v_proj > 0.69197438`, `K_G(3) < 1.44514021`).
     - Order 4: `658379766411`, `1378593`, `6484817`, `658371903002` (`K_G(4) < 1.5188984`).

2. **Independent clean-room blind verifier (`verify/verify_grothendieck_werner_blind.py`):**
   - Zero shared code with `verify/certificate/*.py`, zero floating-point literals or operations (all `112` `/` AST nodes are `Path`/`str` or `Fraction`).
   - Observed replay: exit `0`, `245.3 s` (`4m 05s`), single-child peak RSS `48.1 MiB`, matching all `8/8` order-3 and order-4 directed integers identically, verifying all `935` cubic angle boxes, all `216` POVM height intervals, Section 9 ceilings, and `600` adversarial exact-rational 3- and 4-outcome POVM tests up to `1000:1` radii.

## SHA-256 Digests

| File | SHA-256 |
| :-- | :-- |
| `paper.pdf` | `0641e4037d9b17a77070f399354c44afc5b14119f155a8f4f22d551912be4695` |
| `verify/verify_grothendieck_werner_blind.py` | `db319b2a165f0ed63dd46fe7a6030fc01bfb6257c086b2e92a589b3c306e4e66` |
| `verify/certificate/verify.py` | `b9b46ad51950cbacf4ae45d2bf2ca7afa8384082f61417fd25484978a4675530` |
| `verify/certificate/sphere.py` | `bb6983745b2cbcd925d205dfc397b2b2425c6212b356ed97a4ed07c3ddeb5ac4` |
| `verify/certificate/hopf.py` | `c4a380490ae53eaa1208d1d633d179f68b2f489a7fc1408757c7d27ab7ee7290` |
| `verify/certificate/cubic.py` | `3ba916b95f2ff8e715985db1cc802743783a03054aefacbd5975351ee803f0fe` |
| `verify/certificate/povm.py` | `e8984fb878c8525c8b0634b67f6336d9e69e92d4bac9a6ac037adc93e7b4e219` |
| `verify/certificate/law3.txt` | `7030eb118e9fd9642f00a40996a850d53836750b38eeb8ba4cbde06f22a01f63` |
| `verify/certificate/law4.txt` | `966be021b8e732c00e7bb6af5c7fcc136c02b99cb3cba467bf9e16f305d6a395` |
| `verify/certificate/profiles.txt` | `72871ecf4eda7c096e8de9a642329196d074005e2435f9b6ad9d807821d1ab86` |
| `verify/certificate/hopf.txt` | `20cf6501b3f1fbcf6eaf01a448e768a43b54514edad8c746c48279c2ed0cb278` |
| `verify/certificate/faces.txt` | `d3740c572c4b8309f63821e19d32abe020529caaaf3408c1241197d305c83ccb` |
| `verify/certificate/caps.txt` | `da7e6574efb51612d00a76a4160c19cfd7ebe794e9fc722b42ab7a8fa2df629a` |
