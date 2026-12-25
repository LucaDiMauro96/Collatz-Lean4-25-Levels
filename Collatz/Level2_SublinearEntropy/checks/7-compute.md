# Recomputation check for entry 7

Kind: `compute`. Command:

```bash
python3 Collatz/Level2_SublinearEntropy/checks/recompute.py
```

Exit status: 0. Covered:

- binomial coefficient entropy bound for every `j≤k≤12`, including endpoints;
- upper-tail bound for five thresholds above `1/2` and `k≤12`;
- exact dyadic `Nat.choose` fibers for `k≤8`;
- sublinear logarithmic estimate for `θ=.8,.9,.95` and `k≤6`;
- no-descent/high-tail inclusion with the actual theorem scale for `θ=.999`,
  `k=16,17` (2114 and 4228 bad points respectively).

These are finite checks of the implemented formulas, not substitutes for Lean.
The full log is `checks/recompute.log`.
