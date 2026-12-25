# Recomputation for entry 8

Kind: `compute`. Command:

```bash
python3 Collatz/Level3_DiophantineRigidity/checks/recompute.py
```

Exit status: 0. The program recomputed the exact correction identity and sharp
bound for 270 prefixes (`n=1..30`, `k=0..8`), and checked 38 closed prefixes:
sign of the power gap, positive correction, Diophantine denominator and the
logarithmic upper bound. Every `S=1` case was one of `(1,2,0)` and `(2,2,1)`.
It also checked `C(1,2)=1`, `C(2,2)=2` and equality on all-odd prefixes.
These are finite sanity checks; the general certification is Lean.
