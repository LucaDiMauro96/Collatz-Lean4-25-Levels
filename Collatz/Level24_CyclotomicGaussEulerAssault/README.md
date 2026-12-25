# Level 24 — Cyclotomic Gauss–Euler Assault

## Stato: `PROVED #11`; FSNT e NoCompWindow OPEN

`CollatzGaussEulerAssault.lean` è installato nella libreria `Collatz`, importa soltanto `Mathlib` e passa con zero errori/warning. Tutte le **503/503 dichiarazioni** hanno rapporti reali `#print axioms` contenenti soltanto `propext`, `Classical.choice`, `Quot.sound`.

Il teorema maestro è:

$$\text{FiniteSupportNonTrapping}\to\text{NoCompensatedDropWindow}\to
\forall n\ge1,\ \operatorname{ReachesOne}(n).$$

Entrambe le premesse restano esplicite e aperte. Non è una dimostrazione incondizionata di Collatz.

## Esponente critico e ordine massimo

Per ogni $k\ge4$:

$$3^{2^{k-3}}\equiv1+2^{k-1}\pmod{2^k},\qquad
3^{2^{k-3}}\not\equiv1\pmod{2^k}.$$

Il caso $k=3$ della formula richiesta originariamente è falso: $3\not\equiv5\pmod8$, ed è conservato come certificato esplicito. La formula completa del Level 23, $3^{2^{k-2}}\equiv1\pmod{2^k}$ per $k\ge3$, insieme alla forma critica per $k\ge4$ impedisce periodi più piccoli. Ne segue l'ordine massimo $2^{k-2}$ e l'iniettività delle potenze $3^j$ per $0\le j<2^{k-2}$.

Il percorso diretto tratta $k=3$ separatamente e poi distingue indici bassi/alti con cancellazione coprima. Un secondo percorso indipendente, verificato senza duplicare l'API, usa `orderOf` e `pow_injOn_Iio_orderOf`.

## Evoluzione del residuo di Gauss

Per ogni parola $w$ e il suo prossimo bit $b$, la riduzione modulare e i bound canonici lasciano solo due possibilità: $R(w++[b])=R(w)$ oppure $R(w)+2^{|w|}$. La ricostruzione `parityWord` seleziona il lift corretto: il residuo resta invariato esattamente quando il bit successivo dell'orbita è $b$.

Da ciò seguono:

- `gaussCanonicalResidue_snoc_false`, con aggiunta di $2^{|w|}$ se l'input successivo è dispari;
- `gaussCanonicalResidue_snoc_true_congr`, la congruenza affine con correzione $3C+2^{|w|}$;
- la stazionarietà `gaussCanonicalResidue_snoc_true_eq_self_iff`, esattamente su input dispari.

## Fuga dei blocchi tutti veri

L'induzione fornisce $T^j(2^{j+r}-1)=3^j2^r-1$, quindi

$$R(\operatorname{replicate}(k,\mathrm{true}))=2^k-1.$$

Se `Nat.size n = L` e `parityWord n k = replicate k true`, allora $n=2^k-1$. Ma $n<2^L$, mentre $k\ge L+1$ dà $2^{L+1}\le2^k$, quindi $2^L\le2^k-1$: contraddizione. Il caso $k=L$ non viene rafforzato: $n=3$, $L=k=2$ realizza `[true,true]`.

## Euler drop e fascia di compensazione

Se $C<(2^k-3^S)2^{L-1}$ e $2^{L-1}\le n$, allora $C<(2^k-3^S)n$, quindi l'orbita scende. La non-discesa minimale lo esclude.

Per ogni $L\ge13$, la non-discesa, il lower bound di size e il cap cross-moltiplicato danno

$$(2^k-3^S)2^{L-1+S}\le(3^S-2^S)2^k.$$

Su una coda pari di lunghezza $m$, $S$ e $C$ restano congelati e la forma diventa

$$(2^{k+m}-3^S)2^{L-1+S}\le(3^S-2^S)2^k,$$

conservando il cap al tempo $k$. Queste prove sono uniformi in $L$ e $k$, senza tabelle finite.

## Certificato piccolo e chiusura finale

I 16 blocchi fuel certificano ogni $1\le n\le4096$ con tempo al più 150, quindi $n^*\ge4097$ e $Nat.size(n^*)\ge13$. La chiusura finale riutilizza esattamente il ponte Level 23 sotto FSNT e NoCompWindow. Le leggi uniformi non vengono trasformate in premesse aggiuntive né in una prova delle frontiere.

## Bilancio finale [P] / OPEN

- **[P]** formula di Eulero e cap, congelamento pari, riduzione oscillante, 4096 certificato e size≥13.
- **[P]** formula critica per $k\ge4$, ordine massimo e iniettività per $k\ge3$, con il controesempio $k=3$ esplicito.
- **[P]** Gauss snoc, all-true, Euler drop e fascia uniforme per $L\ge13$, inclusa coda pari.
- **[P]** teorema maestro **condizionato** a FSNT e NoCompWindow.
- **OPEN** `FiniteSupportNonTrapping`, `NoCompensatedDropWindow` e `OscillatingNonCompensation` come frontiere aritmetiche.
- **Nessuna affermazione incondizionata di Collatz.**

## Indice generale dei 24 livelli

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
