# Recomputation check of entry #12

All numerical audits use exact Python integers and none invokes Lean/Lake.

## Cyclotomic and Gauss audits

- Corrected critical/non-one formula verified for every $4\le k\le64$; the explicit $k=3$ failure and full-period identity checked separately.
- Exact order and injectivity checked for every $3\le k\le18$ (131,070 residue/index checks); the independent `orderOf` audit checks 65,534 more.
- All 8,191 words through length 12 checked for canonical bounds, Gauss congruence, parity reconstruction, false/true snoc updates and true stationarity; 16,382 appended-bit cases and 4,160 two-lift cases.
- The witness `w=[true,false]` exercises the nonzero false update $1\to5$ and true stationarity $1\to1$.

## All-true and Euler audits

- All-true orbit and signed-Gauss evaluations through $k=24$, including 325 orbit instances and 8,192 size-shell/word checks. The weakened $k=L$ case is refuted by $n=3$, $L=k=2$.
- Ordinary and even-tail band checks with 8,704 affine/cross-multiplied-cap instances. Strict band failure corresponds to actual descent in 5,801 ordinary and 12,680 even-tail cases.
- The $n=4097$ witness shows why size and positive gap alone do not prove the band: both displayed sides fail without non-drop. The even-tail version has the cap at original $k$.

## Small range and integration

The existing Level 23 audit verifies all 4096 starts by two methods, with maximum first accelerated time 150 uniquely at 3711. The Level 24 proof reuses the sixteen kernel chunks and does not start a new monolithic search.

Direction A checks 480 exact critical factorizations and successor splits through modulus exponent 13. Direction C checks 231 orbit cases, 21 direct signed-Gauss cases and 3,066 size/word cases. The master API checks all 4096 starts, 16 chunks and `size 4096 = size 4097 = 13`.

All 503 exact-source axiom reports and 55 public checks were independently inspected. The optional Lean adversarial certificates compile and use only the three standard axioms.

These computations are finite evidence only. They do not establish FSNT, NoCompensatedDropWindow, their conjunction, or unconditional Collatz.
