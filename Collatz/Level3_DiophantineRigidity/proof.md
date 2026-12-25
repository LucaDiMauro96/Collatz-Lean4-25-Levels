**Status: PROVED — il Livello 3 è formalizzato e verificato in ZFC/Lean, con le ipotesi aperte esplicitamente separate.**

Il gate Siege riporta:

```text
PROVED #8. The argument was checked by: lean, model.
  model: PASS: lettura di fedelta' su sottrazioni, entrambi i cicli S=1, bound, Baker witness-specifico e inversa modale; nessun gap
  compute: PASS: 270 prefissi e 38 chiusi ricomputati per identita', bound, gap, log-riduzione e classificazione S=1
  lean: PASS: Lean e Lake exit 0, zero warning, 116/116 report assiomatici standard
```

## Risultato incondizionato [P]

La correzione ricorsiva `C(0)=0`, pari `C'=C`, dispari `C'=3C+2^i`
soddisfa l'identità esatta del prefisso, prima in `ℤ`:

```
2^k * acceleratedOrbit n k = 3^(cycleOdds n k) * n + cycleCorrectionZ n k.
```

Da essa seguono l'equazione del ciclo in `ℕ` e `ℝ`, la limitazione `3^S≤2^k`,
la positività `C>0` quando `S≥1`, il denominatore `Λ≥1` e l'impossibilità di
`S=0` per un ciclo di periodo positivo.

La classificazione `S=1` contiene **due** rappresentanti:

- `(n,k,i)=(1,2,0)`, con `C=1`;
- `(n,k,i)=(2,2,1)`, con `C=2`.

Solo aggiungendo `Odd n` si ottiene `n=1`. Il modulo contiene anche il
controesempio formale all'unicità senza disparità.

I bound dimostrati sono

```
2^S (C + 2^k) ≤ 3^S 2^k,
C + 2^k ≤ 3^S 2^(k-S),
```

con uguaglianza all-odd nel primo e `S≤k` dimostrato nel secondo. Da qui segue
il vincolo esplicito su `n` attraverso il denominatore diofanteo.

La riduzione logaritmica usa `x=2^k/3^S>1` e `log x<x-1`, quindi

```
0 < k log 2 - S log 3 < C/(n 3^S).
```

Non serve alcuna distinzione `Λ=2,3,4`; la diversa stima `log x<x/3` è
confutata e non utilizzata.

## Risultato condizionato [C] e ipotesi aperte [H]

`BakerEffectiveGapHypothesis c κ` richiede `0<c` e un lower bound effettivo
`c/(max k S+1)^κ ≤ |k log2-S log3|`, con `c,κ∈ℝ` e `Real.rpow`.
`NontrivialCycleExclusionBound c κ` è la disuguaglianza inversa esplicita per
la correzione del testimone canonico.

Sotto queste premesse:

1. `no_nontrivial_cycle_of_diophantine_gap` dimostra che ogni punto periodico
   positivo è `1` o `2`;
2. aggiungendo `NoDivergentOrbitHypothesis` (ogni orbita positiva limitata),
   `collatz_global_convergence_of_rigidity` dimostra che ogni `n≥1` raggiunge
   `1`.

L'esclusione è necessariamente **witness-specifica**: la quantificazione su
ogni soluzione intera astratta includerebbe le dilatazioni spurie di
`2²n=3n+n`, confutate nel modulo. Non si afferma che costanti numeriche di
Baker siano state ottenute, né che la congettura sia dimostrata
incondizionatamente.

## Sintesi modale

`BoxPointwise P → BoxAsDyadic P` è dimostrato [P]. L'inversa universale è
falsa: `P n := n≠2` ha densità diadica uno dalla scala `k=2`, ma fallisce a
`n=2`, anche se tutte le orbite sono limitate. L'inversa resta quindi [H], o
viene ottenuta [C] tramite l'ipotesi di densità positiva uniforme dei
fallimenti.

## Architettura completa $\Delta_{\mathrm{ZFC}}$

- **Livello 1 — Terras:** prefissi modulo `2^k`, identità di Eulero, misura di
  Bernoulli e `terras_density`, **159/159** controlli.
- **Livello 2 — Korec:** entropia di Shannon, code binomiali, Lyapunov
  sub-lineare, decadimento esponenziale con `γ(c)` e modali diadici,
  **156/156** controlli.
- **Livello 3 — Rigidità:** equazione dei cicli, classificazione elementare,
  riduzione logaritmica, Baker/witness exclusion e convergenza condizionata,
  **116/116** controlli.

Nessun livello usa la meta-teoria $\Delta_{\mathrm{MK}}$. I teoremi [P] e [C]
hanno soltanto `propext`, `Classical.choice`, `Quot.sound` o sottoinsiemi.

## Verifiche eseguite

- `lake env lean Collatz/Level3_DiophantineRigidity/CollatzDiophantineRigidity.lean`:
  exit 0, zero errori e zero warning.
- `lake build Collatz`: exit 0, 8709 job.
- `lake build`: exit 0, 8721 job, nessun warning/errore/`sorryAx` nel log.
- `python3 Collatz/Level3_DiophantineRigidity/verify.py`: 116/116 report reali,
  solo assiomi standard; nessun `sorry`, `admit`, `native_decide`, `opaque`
  o assioma custom.
- `python3 Collatz/Level3_DiophantineRigidity/checks/recompute.py`: 270
  prefissi e 38 chiusi superati, inclusi tutti i casi `S=1`.
- Audit indipendente m6: integrazione canonica compilata senza warning e
  contromodelli formali contro inversa modale universale, small-period globale,
  unicità senza `Odd`, stima `log x<x/3` ed esclusione puramente aritmetica.

La tabella completa è [`VERIFICATION.md`](VERIFICATION.md); la guida è
[`README.md`](README.md); i log sono in `checks/`.
