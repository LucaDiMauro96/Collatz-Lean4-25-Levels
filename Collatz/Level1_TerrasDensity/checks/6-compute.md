# Recomputation check of entry 6

Kind: `compute`. Command:

```bash
python3 Collatz/checks/6-recompute.py
```

Exit status: 0. The output is in `6-compute.log`.

The program verifies `7^11 < 2^31`, exhaustively checks the parity-prefix
bijection for every residue and every word for `N=1..8`, and checks that every
no-descent prefix in that finite range has odd frequency strictly above
`11/20`. These are finite sanity checks, not substitutes for the general Lean
proof. The `N=1` empty interval and small trajectories beginning at `2` and
`3` are included.
