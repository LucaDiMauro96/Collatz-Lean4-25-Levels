# Level 22 — Collatz Contradiction Closure

## Stato: `PROVED #9`; chiusura condizionata, due frontiere OPEN

`CollatzContradictionClosure.lean` è installato nella libreria `Collatz`, importa soltanto `Mathlib` e passa con zero errori/warning. Tutte le **383/383 dichiarazioni** hanno rapporti `#print axioms` reali contenenti soltanto `propext`, `Classical.choice`, `Quot.sound`.

Il teorema maestrale è:

$$\text{FiniteSupportNonTrapping}\to\text{OscillatingNonCompensation}\to
\forall n\ge1,\ \operatorname{ReachesOne}(n).$$

**Non è una dimostrazione incondizionata di Collatz.** Entrambe le premesse restano esplicite e aperte. Non vengono introdotte come assiomi, nascoste in strutture o dedotte dai dati finiti.

## Dicotomia ed eliminazione dei rami

Per un ipotetico minimale $n^*$, `minimal_counterexample_dichotomy` dimostra incondizionatamente una delle due alternative:

1. `DefinitiveRebelBranch n*`: da un cutoff almeno `Nat.size n*`, ogni parity word è ribelle;
2. `CompensatedOscillatingBranch n*`: sopra ogni cutoff esiste un tempo con $3^{S_k}<2^k$ e $(2^k-3^{S_k})n^*\le C_k$.

La dicotomia segue da excluded middle e dal lower bound affine del minimale. Non richiede NonTrapping o NonCompensation.

Se vale `FiniteSupportNonTrapping`, il primo ramo è impossibile: a $k=\max(K_0,K_1)$ la parola è ribelle, ma la ricostruzione di Gauss dà $R(parityWord(n^*,k))=n^*$ nella shell $L=Nat.size(n^*)$, esattamente la configurazione esclusa da NonTrapping.

Il secondo ramo è escluso dalla premessa esplicita `OscillatingNonCompensation`. Quindi nessun minimale esiste sotto le due frontiere. Per la chiusura di Collatz, un eventuale nonraggiungente $n\ge3$ produce tramite `Nat.find` un minimale: endpoint 1/2 implicherebbero arrivo a 1, mentre un endpoint minore ≥3 sarebbe un testimone nonraggiungente più piccolo. I casi $n=1,2$ sono diretti; zero è escluso dal quantificatore finale.

## Certificato kernel $1\le n\le4096$

La funzione `reachesOneFuel` percorre ogni orbita una sola volta. Fuel 150 ispeziona esattamente i tempi $0,\dots,150$; la soundness induttiva costruisce un testimone `ReachesOne`, con una variante che fornisce anche $k\le150$.

Sedici certificati separati, uno per ogni `List.range' start 256` con `start=1,257,\dots,3841`, coprono tutti i 4096 input tramite `decide` ordinario e `List.all_eq_true`. Ne segue:

$$n^*\ge4097,\qquad Nat.size(n^*)\ge13.$$

Il massimo tempo accelerato è **150**, unicamente per **3711**, confermato esternamente da due algoritmi e da 24,571 confronti boundary. Il kernel certifica anche che fuel 149 fallisce e fuel 150 riesce su 3711. La scansione ingenua che ricalcolava ogni orbita per ogni tempo è stata scartata dopo aver raggiunto 13 GB; la versione finale è quella con fuel e blocchi separati.

## Compatibilità finita non vacua

I cutoff effettivamente certificati sono:

| Shell | Cutoff | Esclusione certificata |
|---:|---:|---|
| $L=2$ | $K_1=4$ | $4\le k\le12$ |
| $L=3$ | $K_1=7$ | $7\le k\le12$ |
| $L=4$ | $K_1=8$ | $8\le k\le12$ |

Le tabelle List/Nat e l'equivalenza semantica verso i `Finset` escludono ogni parola ribelle nelle shell indicate. Per ogni $5\le L\le12$, `gaussRebelWordSet L 12 ≠ ∅`: dunque nessun cutoff ≤12 annulla queste shell in tutta la finestra. L'audit indipendente verifica che tutte le 36 coppie $5\le L\le k\le12$ sono positive. Il cutoff 13 sarebbe soltanto vacuo e non è presentato come evidenza.

`FiniteSupportCompatibilityThrough12` contiene questi fatti finiti. **Non è una prova di verità o consistenza globale di NonTrapping o NonCompensation.** La seconda frontiera resta asintotica sui grandi $n$; il certificato piccolo elimina soltanto i minimali sotto 4097.

## Architettura dei 22 livelli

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
| 21 — Minimal Counterexample Bridge | Gauss, divergenza degli odd count, parole e implicazioni NonTrapping |
| 22 — Contradiction Closure | Dicotomia, doppia eliminazione, chiusura condizionata e certificati finiti |

Nessuna riga va letta come dimostrazione incondizionata della congettura.

## Verifica

- Sorgente: 2509 linee, 105217 byte; SHA-256 `f815606575a3eb1107439d7f68a328c744a862bc4dfcb3231c5b4ef4813bef32`.
- Build diretta: **46.26 s**, picco **8.846 GB**.
- `lake env lean`: **49.24 s**, picco **8.848 GB**, zero errori/warning.
- `lake build Collatz`: **8729 job**, **51.18 s**, zero errori/warning.
- Assiomi: **383/383** rapporti standard, nessun `sorryAx`.
- Controlli pubblici: **40/40**; esempi avversari aggiuntivi: PASS.
- Revisione indipendente m8: nessun gap sulla clean proof; swarm **8/8** accettato.
- Certificati: **16/16** blocchi; tabelle Gauss **78/78**; cutoffs finiti e ostruzioni incluse.
- Picco massimo finale: **8.847.908.864 byte**, sotto 13 GB.
- Gate e argomento: `proof.md`, `checks/siege-gate.log`.
- Dettagli e tabella completa: `VERIFICATION.md`.
- Manifest deterministico: `checks/SHA256SUMS`.
