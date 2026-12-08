# Replay the Ehrhart root checks

Run these commands from the extracted replay directory with Python 3.14.4. The data directory contains the exact arithmetic transcripts.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/composition_roots.py 1 18
nice -n 10 python3 -B code/composition_replay.py 13 18
nice -n 10 python3 -B code/redteam_composition.py
nice -n 10 python3 -I -B code/three_part_covariance_replay.py
nice -n 10 python3 -I -B code/short_suffix_replay.py
nice -n 10 python3 -I -B code/short_suffix_controls.py
nice -n 10 python3 -B code/height_two.py
nice -n 10 python3 -B code/star_search.py 76
nice -n 10 python3 -B code/redteam_replay.py
nice -n 10 python3 -B code/four_part_replay.py
nice -n 10 python3 -I -B code/independent_four_part.py
nice -n 10 python3 -I -B code/stage19_bernstein.py
nice -n 10 python3 -B code/stage19_exact.py
nice -n 10 python3 -I -B code/common_interlacer_obstruction.py
```

Text is licensed CC BY 4.0. Code is licensed Apache-2.0.
