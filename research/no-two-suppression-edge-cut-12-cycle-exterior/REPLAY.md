# Replay the double-suppressed two-edge-cut check

Run from the root of the extracted source archive. GCC 15.2.0 was used for both C++20 implementations.

```sh
mkdir -p .replay
export TMPDIR="$PWD/.replay"
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic \
  code/stage6_verify_double_cut.cpp -o .replay/author
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror \
  code/redteam6_check.cpp -o .replay/independent
nice -n 10 .replay/author
nice -n 10 .replay/independent
nice -n 10 .replay/author --empty-compatibility  # expected exit 1
nice -n 10 .replay/independent --empty          # expected exit 1
```

Each checker covers 60,984 labelled orders, including 42,504 cut-admissible orders in 691 symmetry classes. The author checker reports 323,303 forced zeros. The independent checker reports 130,535 forced zeros, with a different sweep order and stopping rule, and checks 65,109 compatibility probes by direct conservation and explicit cycle-edge trials. The controls remove compatible pairs and must reject the first unresolved class. The graph reduction is written and independently AI-reviewed. The replays check its finite step.

- Author source SHA-256 `46b54b73d29f07566abf9d87ec0a9a1893c93ee0ca94a75ed7ec81d5c4e16f84`
- Independent source SHA-256 `a905040a53d6c5bfb39a8f0c912ba74ad74b25c1e7c84c0226051a5c98a18076`
