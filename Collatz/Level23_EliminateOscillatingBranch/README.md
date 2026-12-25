# Level 23 — Eliminate Oscillating Branch

## Stato: `PROVED #11`; FSNT e NoCompWindow OPEN

`CollatzEliminateOscillating.lean` è installato nella libreria `Collatz`, importa soltanto `Mathlib` e passa con zero errori/warning. Tutte le **450/450 dichiarazioni** hanno rapporti reali `#print axioms` contenenti soltanto `propext`, `Classical.choice`, `Quot.sound`.

La chiusura finale è:

$$\text{FiniteSupportNonTrapping}\to\text{NoCompensatedDropWindow}\to
\forall n\ge1,\ \operatorname{ReachesOne}(n).$$

Entrambe le premesse restano esplicite e aperte. Non è una prova incondizionata di Collatz.

## Formula di Eulero

Con $S_k=cycleOdds(n,k)$, la correzione è la somma cronologica

$$cycleCorrection(n,k)=\sum_{j<k,\ T^j(n)\text{ dispari}}
3^{S_k-1-S_j}2^j.$$

Se $j<k$ è dispari, il passo stesso dà $S_j<S_k$: l'incremento dell'esponente nell'induzione è quindi esatto anche con sottrazione naturale. Un nuovo passo dispari triplica i vecchi termini e aggiunge $2^k$; un passo pari non cambia nulla.

Sono inoltre dimostrati:

$$C_k2^{S_k}\le(3^{S_k}-2^{S_k})2^k,$$
$$C_k\le(3^{S_k}-2^{S_k})2^{k-S_k},$$

e il lower bound $2^{k-1}\le C_k$ quando l'ultimo input è dispari.

## Congelamento sulle code pari

Se i passi $k,\dots,k+m-1$ sono pari, allora $S_{k+m}=S_k$ e $C_{k+m}=C_k$. Quindi

$$2^{k+m}T^{k+m}(n)=3^{S_k}n+C_k.$$

Il numeratore resta congelato; non viene aggiunto alcun fattore $2^m$ a destra. Per un minimale, la non-discesa esclude la disuguaglianza stretta opposta, incluso il caso limite $k+m=0$.

`NoCompensatedDropWindow` richiede, per ogni minimale $n\ge4097$ e ogni $k\ge1$ con $3^{S_k}<2^k$, la disuguaglianza $C_k<(2^k-3^{S_k})n$. Il ramo oscillante compensato fornisce invece il lower bound opposto: ne segue `OscillatingNonCompensation`. La chiusura del Level 22 collega questa riduzione a FSNT, mantenendo entrambe le frontiere aperte.

## Finestre certificate $3\le n\le4096$

I 16 certificati fuel del Level 22 forniscono un tempo $k\le150$ con orbita uguale a 1. Per $n\ge3$, il tempo è positivo e $1<n$. L'equivalenza additiva di discesa dà prima $3^{S_k}<2^k$ e poi

$$C_k<(2^k-3^{S_k})n.$$

Ogni intero nell'intervallo ha quindi una finestra esplicita di discesa non compensata. Non viene eseguita una nuova scansione monolitica.

## Soglia critica e massimi non ribelli

Per una parola non ribelle, con gap $g=2^k-3^S>0$:

$$n_{\mathrm{crit}}=C/g+1,\qquad
n_{\mathrm{crit}}\le n\iff C<g\,n.$$

La prova usa `Nat.div_lt_iff_lt_mul`, senza approssimazioni. `boolWords` enumera tutte le parole della lunghezza data e `mem_boolWords_iff` ne certifica la completezza.

Un solo fold per profondità calcola insieme $(\max C,\max n_{\mathrm{crit}})$, scartando le parole ribelli:

| $k$ | Coppia | $k$ | Coppia |
|---:|---:|---:|---:|
| 0 | (0,0) | 7 | (520,12) |
| 1 | (0,1) | 8 | (1688,130) |
| 2 | (2,3) | 9 | (3376,13) |
| 3 | (4,1) | 10 | (10640,37) |
| 4 | (20,3) | 11 | (21280,17) |
| 5 | (76,16) | 12 | (65888,35) |
| 6 | (152,5) | | |

Il valore 527345, massimo su **tutte** le parole, non è usato: l'obiettivo richiede soltanto le parole non ribelli. La versione congiunta evita due traversate e ha ridotto il picco del preview da 12.744 GB a 11.139 GB.

## Motore ciclotomico per il Level 24

Per $A=a^e$ con $a$ dispari, se $A\equiv1\pmod{2^k}$ allora $2\mid A+1$ e

$$(1-A)(A+1)=1-A^2.$$

Ne segue $A^2\equiv1\pmod{2^{k+1}}$. Per induzione:

$$3^{2^{k-2}}\equiv1\pmod{2^k}\qquad(k\ge3).$$

Il caso $k=2$ è esplicitamente refutato. Non si afferma che l'esponente sia l'ordine esatto. `wordCorrection_snoc` fornisce l'aggiornamento cronologico usato dal motore.

## Panoramica dei 23 livelli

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
| 21 — Minimal Counterexample Bridge | Gauss, divergenza degli odd count e implicazioni NonTrapping |
| 22 — Contradiction Closure | Dicotomia, doppia eliminazione e chiusura condizionata |
| 23 — Eliminate Oscillating Branch | Formula di Eulero, code pari, soglie critiche e motore ciclotomico |

Nessuna riga va letta come dimostrazione incondizionata della congettura.

## Verifica

- Sorgente: 3108 linee, 132108 byte; SHA-256 `b6da40eb744a344f7e4c3ac5abca8ed4a8a072f19620dade9e18bb6d26900215`.
- Build diretta: **57.35 s**, zero errori/warning.
- `lake env lean`: **57.05 s**, zero errori/warning.
- `lake build Collatz`: **8730 job**, **1:00.88**, zero errori/warning.
- Assiomi: **450/450** rapporti standard, nessun `sorryAx`.
- Controlli pubblici: **50/50**.
- Revisione indipendente m8: **nessun gap** sul prefisso sigillato e sulle 67 nuove dichiarazioni.
- Picco massimo: **11.574.628.352 byte**, sotto 13 GB.
- Gate: `proof.md`, `checks/siege-gate.log`.
- Tabella completa: `VERIFICATION.md`.
- Manifest deterministico: `checks/SHA256SUMS`.
