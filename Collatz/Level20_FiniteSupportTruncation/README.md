# Level 20 — Finite Support Truncation

## Stato: `PROVED #10`

`CollatzFiniteSupportTruncation.lean` è installato e verificato con solo `import Mathlib`, zero errori/warning e i soli assiomi standard `propext`, `Classical.choice`, `Quot.sound` su **286/286 dichiarazioni**.

Sono dimostrati supporto finito e anelli, cattura quasi-ribelle, tutte le 78 intersezioni `FiniteSupportShell L k ∩ RebelSet k` per $1\le L\le k\le12$, la decomposizione per anelli e il controesempio minimale condizionato. Nessuna ipotesi residua nascosta e nessuna affermazione globale di Collatz.

## Supporto finito e anelli

Per $L\le k$:

$$\#\{x\in\mathrm{Fin}(2^k):x.val<2^L\}=2^L,$$

con equivalenza tra supporto e annullamento dei bit da $L$ in poi. Per $L\ge1$, l'anello

$$2^{L-1}\le x.val<2^L$$

ha cardinalità $2^{L-1}$. Se `Nat.size n = L`, allora $2^{L-1}\le n<2^L$ e la proiezione canonica appartiene all'anello. Il caso $L=0$ è separato: l'anello è vuoto, non ha cardinalità 1.

Gli anelli positivi e il residuo zero partizionano `Fin (2^k)`. Questo fornisce la decomposizione usata per `RebelCount`.

## Cattura quasi-ribelle

Sia $S=cycleOdds(n,k)$ e $C=cycleCorrection(n,k)$. L'identità è

$$2^kT^k(n)=3^S n+C,\qquad C\le(3^S-2^S)2^{k-S}.$$

Se `Nat.size n = L`, $L\ge2$, e $n\le T^k(n)$:

- per $3^S\le2^k$, si ottiene $(2^k-3^S)n\le C$ e si usa $2^{L-1}\le n$;
- per $2^k<3^S$, la disuguaglianza segue dalla nonnegatività.

Quindi

$$2^k2^{L-1}\le3^S2^{L-1}+(3^S-2^S)2^{k-S}.$$

`QuasiRebelSet L k` è definito esattamente da questa disuguaglianza. Per $k\ge L$, il residuo di $n$ appartiene a `FiniteSupportShell L k ∩ QuasiRebelSet L k`.

Non è lo stesso di `RebelSet`: il modulo contiene anche un esempio esplicito `quasiRebel_not_rebel_example`. La disuguaglianza non fornisce da sola decadimento o esclusione di cicli.

## Le 78 intersezioni e la decomposizione

Le 78 coppie sono certificate individualmente dal kernel. I totali esterni sono:

| $k$ | RebelCount | $k$ | RebelCount |
|---:|---:|---:|---:|
| 0 | 1 | 7 | 29 |
| 1 | 1 | 8 | 37 |
| 2 | 1 | 9 | 130 |
| 3 | 4 | 10 | 176 |
| 4 | 5 | 11 | 562 |
| 5 | 6 | 12 | 794 |
| 6 | 22 | | |

Le 30 intersezioni vuote sono:

```text
(1,2)
(1,4), (2,4)
(1,5), (2,5)
(1,6), (2,6)
(1,7), (2,7), (3,7)
(1,8), (2,8), (3,8), (4,8)
(1,9), (2,9), (3,9), (4,9)
(1,10), (2,10), (3,10), (4,10)
(1,11), (2,11), (3,11), (4,11)
(1,12), (2,12), (3,12), (4,12)
```

La valutazione diretta di `Fin 4096` superava il budget. Il metodo finale usa `List.range'` e `List.countP` sui valori naturali. Il teorema `shellRebel_inter_card_eq_natCount` dimostra una sola equivalenza generale tra quel calcolo e il cardinale dell'intersezione, tramite `List.Nodup.card_eq_countP` e `Finset.card_bij`. Tutte le 78 coppie sono poi trasferite alle finset senza `native_decide`.

La decomposizione dimostrata è

$$R_k=(\text{if }2^k\le1\text{ then }1\text{ else }0)+
\sum_{L\in[1,k]}\#(\mathrm{Shell}_{L,k}\cap\mathrm{RebelSet}_k).$$

A $k=0$ il termine eccezionale è 1 e la somma è vuota; per $k\ge1$, lo zero non è ribelle.

## Controesempio minimale

`IsMinimalCounterexample n` richiede $n\ge3$, nessuna discesa positiva e una discesa positiva per ogni $m\ge3$ minore di $n$.

Dato un iniziale `NeverReachesOne n` con $n\ge3$, `Nat.find` produce il minimo `n*`:

- se un endpoint è almeno 3, la coda è un testimone non raggiungente più piccolo, contro la minimalità;
- se l'endpoint è 1 o 2, il valore iniziale raggiunge 1, contraddizione.

Quindi `n*` non scende mai. Per $k\ge Nat.size(n*)$ appartiene a `Shell ∩ QuasiRebelSet`; se inoltre $2^k\le3^S$, appartiene a `Shell ∩ RebelSet`. L'esistenza del minimo è condizionata al testimone iniziale: non viene affermata incondizionatamente.

## Panoramica dei venti livelli

| Livello | Contenuto effettivo |
|---|---|
| 1 — Terras Density | Prefissi diadici e riduzioni di densità |
| 2 — Sublinear Entropy | Entropia binomiale e stime sublineari |
| 3 — Diophantine Rigidity | Equazioni dei cicli e rigidità diofantea |
| 4 — 2-adic Finitary Bridge | Stati 2-adici e ponti finitari |
| 5 — Frontier Architecture | Riduzioni costruttive sulla frontiera |
| 6 — Continued Fractions | Correzione, frazioni continue e piccoli periodi |
| 7 — Penultimate Bridge | Bound di periodo e ponte penultimo |
| 8 — Master/Bit-Run Sieve | Architettura e setacci finiti |
| 9 — Residue Sieve 256 | Classi eccezionali su 256 stati |
| 10 — Survivor Tree 16 | Albero dei sopravvissuti e discesa |
| 11 — Adaptive Sieve | Setacci adattivi e finestra lineare refutata |
| 12 — Bit Entropy Potential | Potenziale binario e drift condizionato |
| 13 — Cycle Exclusion | Equazioni di ciclo e casi finiti |
| 14 — Carry Barrier Isolation | Barriere di riporto e isole |
| 15 — Multi-Step Dynamics | Dinamiche multi-passo e barriere |
| 16 — Island/Zero Compensation | Compensazione di isole e zeri |
| 17 — Non-Descent Rigidity | Identità affine, parole modulo $2^k$, prima discesa |
| 18 — Transfer Operator | Preimmagini, dualità e mixing per $K=4,6$ |
| 19 — Weighted Transfer | Generatrice, Chernoff, rango uno e contrazione |
| 20 — Finite Support | Troncamento, anelli, quasi-ribelli e minimale |

Nessuna riga va letta come dimostrazione della congettura di Collatz.

## Verifica

- Build diretta: PASS, 23,77 s.
- `lake build Collatz`: PASS, **8727 job**, 27,41 s.
- Assiomi: **286/286** rapporti standard.
- Controlli pubblici: **25/25** in `checks/KeyStatements.lean`.
- Intersezioni certificate: **78/78**; intersezioni vuote: **30/30**.
- Picco massimo: **8.641.265.664 byte**, sotto 12 GB.
- Overhead massimo sulla baseline: **1.728.864.256 byte**.
- Audit statico: `checks/static-audit.json` = PASS.
- Dettagli e tabella completa: `VERIFICATION.md`.
- Stato matematico e gate: `proof.md` e `checks/siege-gate.log`.
- Manifest deterministico: `checks/SHA256SUMS`.
