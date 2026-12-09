# Replay the finite checks

The combined replay archive preserves the four first-edition commands and the general-proof example command. See the Verification appendix for the two working directories, exact inputs and expected outputs. The universal claims are deductive. The Python 3.14.4 programs use exact arithmetic on the recorded examples.

In the extracted source archive, run `nice -n 10 python3 -I -B redteam/check_stage_five.py`. Compare the output with `redteam/stage-five-check.txt`. This independent check verifies the stated cyclic and Johnson examples.
