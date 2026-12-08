# Exploratory character-table checks

The proof in the paper is a written argument. These checks reproduce selected consequences and document a finite search. The scanner compares character values by exact cross-multiplication in GAP's cyclotomic arithmetic. The modular fixtures reconstruct ordinary character values on the regular classes from the decomposition matrix.

From the extracted replay archive, use Python 3.14 and the checked TSV and JSON outputs.

```sh
sha256sum -c SHA256SUMS
nice -n 10 /usr/bin/python3 -I -B code/check_controls.py | cmp - data/controls-python.tsv
nice -n 10 /usr/bin/python3 -I -B code/merge_smallgroups.py | cmp - data/smallgroups.tsv
nice -n 10 /usr/bin/python3 -I -B code/check_scan.py | cmp - data/summary.json
```

The Python checks recompute orthogonality and ratios on the control tables, rebuild the split scan log, and check its coverage and arithmetic sieve.

To recompute the GAP outputs, use GAP 4.15.1 with SmallGrp 1.5.4 and CTblLib 1.3.11. The original host had 12 logical CPUs on an Intel Core i5-10400 and about 25.4 GiB Linux memory. It used at most six simultaneous jobs. The named-table census took 383 s wall time and the split group census took about 21 minutes elapsed. Raw timings, package versions, scan output and the TSV certificate format are in `data/`; `data/setup-packages.tsv` gives the independent package checksums. With GAP on the PATH, run the archived executable wrapper as follows.

```sh
printf '%s\n' 'RunControls();' 'QUIT;' | code/gap-local code/scan.g
printf '%s\n' 'RunLibrary();' 'QUIT;' | code/gap-local code/scan.g
printf '%s\n' 'RunSmall(1,2000,"defect",0);' 'QUIT;' | code/gap-local code/scan.g
code/gap-local code/scan.g code/check_brauer.g
```

The search examined 2,678 named ordinary tables and 12,813 tables of groups of order at most 2,000 after the proved order and subgroup sieves. It returned zero unequal-degree pairs. The authorship and independent AI review are disclosed in the paper.
