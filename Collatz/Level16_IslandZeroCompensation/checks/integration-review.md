# Coordinator review — integrated Level 16 candidate

## Verdict inputs

- Accepted swarm: `smy0ap7pj`, members m1–m8, model `moonshotai/kimi-k3.1-pro`.
- Integrated source SHA-256: `fb42f1eb177393325ef2a1396fb86f498005b385c05cdfd586b0f95b62a7ebef`.
- Ordinary integrated Lean build: exit 0, 1463.63 seconds, maximum RSS 14172684 KiB, zero errors/warnings.
- Public declarations: 423; axiom reports: 423; only `propext`, `Classical.choice`, `Quot.sound`.
- Finite data: 65533 witnesses, 256 chunks sized 253+255×256, 256 dispatch branches.
- Integration manifest: `sha256sum -c checks/SHA256SUMS` passed in the preserved m7 tree.

## Independent coordinator recomputation

A separate exact-integer script compared the Lean GrowthWitness table with the sealed Level 15 source: all 16 multipliers matched. It recomputed every block orbit, found exactly the +2 island cases (1,1), (2,3), (3,1) with zero changes 0,-3,+1, and found exactly the five prefix failures (2,1),(2,2),(3,1),(4,1),(4,2). It confirmed the named orbit 233013→21845 in five steps, canonical values (I,Z,P,R3)=(9,8,37,83)→(15,7,38,76), and the stronger 79→202 counterexample.

The E audit was rerun from m8 with `python3 audit_certificate.py`: all 65533 source witnesses matched the independent CSV, every earlier orbit value was a non-drop, c=12 failed exactly at 27 and 31, c=13 had no failures, and all recorded hashes matched. The Lean lower-bound argument for `IsLeast` was read directly: c<13 gives c≤12, monotonicity gives RegWorks 12, and the checked n=31 obstruction closes the contradiction. No whole-table earliestness Lean claim is needed.

## Statement review

The conditional convergence theorems retain a global BoundedPotentialDrop premise; no drift witness is constructed. Signed potential changes use Int before subtraction. The prefix is Option-valued and distinguishes absence from an empty prefix. The even recurrence retains quotient parity and the nonzero quotient premise. The literal compensation and prefix propositions are negated explicitly. The finite RegWorks predicate ranges only over 3≤n<65536 and implies no global drift or Collatz statement.

The installed main was compared byte-for-byte with the accepted m7 main before the standalone project build.
