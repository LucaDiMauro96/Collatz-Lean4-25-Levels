# Level 25 — Gauss Finite Support Closure

## Stato: `PROVED #11`; FSNT dinamica e NoCompWindow OPEN

`CollatzGaussClosure.lean` è il modulo autonomo conclusivo della torre. Importa soltanto `Mathlib`, usa il namespace `CollatzGaussClosure` e passa con zero errori/warning. Contiene **644 dichiarazioni**, di cui **141 nuove** dopo la base sigillata del Livello 24 rinominata; tutte hanno rapporti reali `#print axioms` contenenti soltanto `propext`, `Classical.choice`, `Quot.sound`.

Il teorema maestro è:

$$\text{FiniteSupportNonTrappingDynamic}\to\text{NoCompensatedDropWindow}\to
\forall n\ge1,\ \operatorname{ReachesOne}(n).$$

Entrambe le premesse restano esplicite e aperte. `FiniteSupportNonTrappingDynamic` è dimostrato equivalente alla FSNT del Livello 24, ma questa equivalenza non dimostra nessuna delle due forme. Non viene affermata una dimostrazione incondizionata di Collatz.

## Coerenza dei prefissi [P]

`gaussCanonicalResidue_append_eq_self_iff` caratterizza la stazionarietà del residuo su `w₀ ++ w₁` tramite la parola di parità dell'orbita traslata di `w₀.length` passi. La prova è per induzione inversa sul suffisso: prima forza la stazionarietà del prefisso mediante congruenza e bound canonici, poi identifica l'ultimo bit con la legge `snoc_eq_self_iff`.

Il toolkit associato dimostra `R(parityWord n k)=n % 2^k`, equivalenza fra parole uguali e congruenza modulo `2^k`, iniettività sotto `2^k`, decomposizione additiva delle parole e trasporto affine su tutti i lift.

## Fuga uniforme dei suffissi [P]

Il cap additivo `cycleCorrection n k + 2^k ≤ 3^k` e l'identità affine danno

$$2^k(T^kn+1)\le3^k(n+1).$$

Un suffisso `replicate m true` forza `2^m ∣ T^{k₀}N+1`. Se `N<2^L`, ne segue `2^{k₀+m}≤2^{2k₀+L}`, impossibile per `m ≥ k₀+L+1`. Quindi il residuo è almeno `2^L`. `uniform_suffix_all_true_escape` ottiene la soglia richiesta `m ≥ 3k₀+L+2` come corollario.

La soglia forte è ottimale: con prefisso vuoto e `m=L`, il residuo `2^L-1` sta nella fascia `L`. La dimostrazione non usa l'inferenza falsa `R(w₀)=R(w₀++w₁)`, confutata esplicitamente da `w₀=[]` e `w₁=TT`.

## Rigidità periodica [P]

Per i quattro blocchi

| blocco | costante `d` |
|---|---:|
| `[true,true]` | 1 |
| `[true,true,false]` | 5 |
| `[true,false,true]` | 7 |
| `[false,true,true]` | 10 |

ogni prefisso di lunghezza `k` soddisfa

$$2^k\mid gaussCanonicalResidue(w)+d.$$

La legge segue dalla formula di append della correzione, dall'induzione additiva `C(u^t)+d2^{t|u|}=d9^t` e dalla cancellazione coprima. Se `d≤2^k`, allora `R(w)+d=2^k`; se `2^L+d≤2^k`, allora `R(w)≥2^L`, quindi la fascia `L` è esclusa. `periodic_rebel_word_escape_p2_p3` espone questa chiusura uniforme.

Le ripetizioni piene sono ribelli; alcuni prefissi parziali non lo sono e sono conservati come certificati avversari. Le quattro tabelle fino a `k=12` sono dimostrate nel kernel con formule uniformi o unicità modulare e quozienti espliciti, senza `native_decide`.

## Equivalenza FSNT [P] e frontiere OPEN

`finiteSupportNonTrapping_iff_no_rebel_orbit` dimostra che FSNT equivale a:

$$\forall L\ge13,\ \exists K_1\ge L,\ \forall n\in[2^{L-1},2^L),\
\forall k\ge K_1,\ 3^{cycleOdds(n,k)}<2^k.$$

Per `L≥13` le due direzioni usano la ricostruzione di Gauss. Per `2≤L<13`, il certificato di raggiungimento di 1 fino a 4096 dà un tempo `k₀≤150`; il ciclo `1↔2` e la disuguaglianza simbolica `729^{151}3^r<1024^{151}4^r` forniscono il cutoff uniforme `K₁=1660`.

- **[P]** equivalenza fra FSNT e la sua forma dinamica;
- **[P]** maestro e assenza del controesempio minimale **condizionati** a FSNT dinamica e NoCompWindow;
- **OPEN** `FiniteSupportNonTrapping`, `FiniteSupportNonTrappingDynamic` e `NoCompensatedDropWindow`;
- **Nessuna affermazione incondizionata di Collatz.**

## Verifica

- Sorgente: 5.595 righe, 243.867 byte; SHA-256 `795b5fa47a84b5e5d2143ce3b5fe4dc451760417e28eeae1c48acdaa54951ad8`.
- `lake env lean`: zero errori/warning, 58,87 s, picco 11.147.587.584 byte.
- `lake build Collatz`: **8.732 job**, zero errori/warning, 1:04,02, picco 11.034.398.720 byte.
- Assiomi: **644/644** rapporti standard; dieci dichiarazioni senza assiomi.
- Controlli pubblici: **196/196**.
- Picco massimo: **11.230.347.264 byte** nell'audit completo degli assiomi, sotto 13 GB.
- Tabella completa: `VERIFICATION.md`.
- Gate: `PROVED #11. The argument was checked by: lean, model.` (`proof.md`, `checks/siege-gate.log`).
- Revisione indipendente m6: **30/30 controlli**, `PASS_NO_GAP` (`checks/12-model.md`).
- Manifest deterministico: `checks/SHA256SUMS`.

## Indice maestro dei 25 livelli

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
| 24 — Cyclotomic Gauss–Euler Assault | Ordine massimo, Gauss snoc, all-true e fascia uniforme |
| 25 — Gauss Finite Support Closure | Prefissi, suffissi all-true, rigidità periodica ed equivalenza FSNT |

Nessuna riga va letta come dimostrazione incondizionata della congettura.

## Verifica

- Sorgente: 3828 linee, 164006 byte; SHA-256 `63c6b86dab81a5341ec5299915dd2ec71c573d7c384f11dc0cb9f8cc557487bf`.
- Build diretta: **71.21 s**, zero errori/warning.
- `lake env lean`: **1:12.27**, zero errori/warning.
- `lake build Collatz`: **8731 job**, **1:21.93**, zero errori/warning.
- Assiomi: **503/503** rapporti standard, nessun `sorryAx`.
- Controlli pubblici: **55/55**.
- Revisione indipendente m5: **26/26 enunciati**, 503 rapporti sugli assiomi e 55 controlli; esito finale `PASS_PINNED_NO_GAP` dopo la correzione dei metadati RSS (`checks/12-model.md`).
- Picco massimo: **11.357.663.232 byte** (`work/IntegrationFull.lean`, byte-identico al modulo installato), sotto 13 GB.
- Gate: `proof.md`, `checks/siege-gate.log`.
- Tabella completa: `VERIFICATION.md`.
- Manifest deterministico: `checks/SHA256SUMS`.
