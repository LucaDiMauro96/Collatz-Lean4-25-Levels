# Level 19 — Weighted Transfer and Concentration

## Stato

Il modulo corretto `CollatzWeightedTransfer.lean` è installato e verificato con solo `import Mathlib`, zero errori/warning e i soli assiomi standard `propext`, `Classical.choice`, `Quot.sound` su **321/321 dichiarazioni**.

La formulazione letterale congiunta è **`REFUTED #12`**: la normalizzazione $2/(1+\lambda)$ produce una proiezione idempotente, non una contrazione stretta globale; il rapporto di Chernoff senza il denominatore 2 è errato; la riduzione globale dei sopravvissuti alle classi ribelli resta aperta. I risultati corretti A–D sono invece dimostrati senza ipotesi nascoste.

## Funzione generatrice e massa

L'operatore è

$$W_{K,\lambda}\mu(r)=\frac12\left(\mu(e_K(r))+\lambda\mu(o_K(r))\right),$$

con $e_K,o_K$ residui delle due controimmagini complete del passo accelerato. La biezione delle fibre dà, per ogni $\lambda\in\mathbb Q$ e ogni $k$:

$$\sum_{n\in\mathrm{Fin}(2^k)}\lambda^{cycleOdds(n,k)}=(1+\lambda)^k.$$

Ogni parola con $S$ passi dispari corrisponde a una sola classe modulo $2^k$; quindi la somma è $\sum_{S=0}^k\binom{k}{S}\lambda^S$. Per $k\le K$, `weightedTransfer_iterate_one` calcola la massa dopo $k$ iterazioni dalla densità costante 1 come

$$2^{K-k}\sum_{n\in\mathrm{Fin}(2^k)}\lambda^{cycleOdds(n,k)}=2^{K-k}(1+\lambda)^k.$$

## Chernoff e decadimento

Se $m_k$ è il minimo intero con $2^k\le3^{m_k}$ e $R_k$ conta i residui con $2^k\le3^{S(n,k)}$, la dominanza puntuale per $\lambda\ge1$ dà

$$R_k\lambda^{m_k}\le(1+\lambda)^k.$$

Da $3^5<2^8$ segue $5k\le8m_k$. Un certificato razionale all'ottava potenza produce, per $\lambda=2$ e $\lambda=3/2$, il bound uniforme

$$\frac{R_k}{2^k}\le\left(\frac{39}{40}\right)^k,$$

valido per ogni $k$, incluso zero. Non è affermato che il tasso sia ottimo né che $\lambda=1$ fornisca un fattore stretto. La base corretta del confronto di Chernoff contiene il denominatore 2; la scrittura $(1+\lambda)/\lambda^\theta<1$ senza quel denominatore è falsa per ogni $\lambda\ge1$.

## Rango uno e contrazione

Per ogni $K$ e ogni $\lambda$ razionale, non soltanto per i casi richiesti:

$$W_{K,\lambda}^K\delta_x(r)=2^{-K}\lambda^{cycleOdds(x,K)}.$$

Quindi $W_{K,\lambda}^K=2^{-K}\mathbf1\otimes v_\lambda$, con $v_\lambda(x)=\lambda^{cycleOdds(x,K)}$. La binomiale dà autovettori destri e sinistri con autovalore $((1+\lambda)/2)^K$:

| $K$ | $\lambda=3/2$ | $\lambda=2$ |
|---:|---:|---:|
| 4 | $625/256$ | $81/16$ |
| 6 | $15625/4096$ | $729/64$ |

La normalizzazione $2/(1+\lambda)$ trasforma la potenza in una proiezione con righe di probabilità. Essa fissa il vettore costante, quindi non è una contrazione globale; annulla esattamente il kernel del pairing pesato.

Per la contrazione globale serve il fattore supplementare $(1+\lambda)^{-1}W_{K,\lambda}$. La sua $K$-potenza è $2^{-K}$ volte la proiezione, e per $K>0$, $\lambda>0$ e ogni $\mu\ne0$:

$$\left\|\left((1+\lambda)^{-1}W_{K,\lambda}\right)^K\mu\right\|_\infty<\|\mu\|_\infty.$$

## Ponte affine

La rigidità parola/residuo e l'identità $2^k x_k=3^S n+C$ sono locali al modulo. Nel regime $3^S\le2^k$:

$$x_k<n\quad\Longleftrightarrow\quad C<(2^k-3^S)n.$$

Questo è il ponte corretto. Sono inoltre formalizzati la forma intera senza sottrazione naturale troncata, i criteri di discesa e i controesempi alle letture troppo forti. Non viene rivendicata una misura globale dei sopravvissuti né l'esclusione di cicli non banali.

## Panoramica dei diciannove livelli

| Livello | Contenuto effettivo |
|---|---|
| 1 — Terras Density | Prefissi diadici e riduzioni di densità, senza convergenza globale |
| 2 — Sublinear Entropy | Entropia binomiale e stime sublineari |
| 3 — Diophantine Rigidity | Equazioni dei cicli e rigidità diofantea condizionata |
| 4 — 2-adic Finitary Bridge | Stati 2-adici e ponti finitari |
| 5 — Frontier Architecture | Riduzioni costruttive sulla frontiera |
| 6 — Continued Fractions | Correzione, frazioni continue e piccoli periodi |
| 7 — Penultimate Bridge | Bound di periodo e ponte penultimo |
| 8 — Master/Bit-Run Sieve | Architettura e setacci finiti, nessuna prova globale |
| 9 — Residue Sieve 256 | Classi eccezionali su 256 stati e frontiera di densità |
| 10 — Survivor Tree 16 | Albero dei sopravvissuti e certificati di discesa |
| 11 — Adaptive Sieve | Setacci adattivi e refutazione della finestra lineare |
| 12 — Bit Entropy Potential | Potenziale binario e frontiera condizionata di drift |
| 13 — Cycle Exclusion | Equazioni di ciclo e casi finiti, non esclusione generale |
| 14 — Carry Barrier Isolation | Barriere di riporto e isole finite |
| 15 — Multi-Step Dynamics | Dinamiche multi-passo e barriere certificate |
| 16 — Island/Zero Compensation | Compensazione di isole e zeri, casi finiti |
| 17 — Non-Descent Rigidity | Identità affine, parole modulo $2^k$ e certificati di prima discesa |
| 18 — Transfer Operator | Preimmagini, dualità e mixing esatto per $K=4,6$ |
| 19 — Weighted Transfer | Generatrice, Chernoff, rango uno generale e contrazione normalizzata |

Nessuna riga va letta come dimostrazione della congettura di Collatz.

## Verifica

- Build diretta: PASS, 4,10 s.
- `lake build Collatz`: PASS, **8726 job**, 6,95 s.
- Assiomi: **321/321** rapporti standard; 3 dichiarazioni senza assiomi.
- Controlli pubblici: **41/41** in `checks/KeyStatements.lean`.
- Picco massimo: **7.165.771.776 byte**; overhead massimo **254.066.688 byte** sulla baseline.
- Audit statico: `checks/static-audit.json` = PASS.
- Dettagli e tabella completa: `VERIFICATION.md`.
- Stato matematico e gate: `proof.md` e `checks/siege-gate.log`.
- Manifest deterministico: `checks/SHA256SUMS`.
