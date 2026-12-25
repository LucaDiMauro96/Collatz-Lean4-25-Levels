# Livello 3 — Rigidità diofantea, cicli e modalità puntuale

Il modulo [`CollatzDiophantineRigidity.lean`](CollatzDiophantineRigidity.lean)
è autonomo (`import Mathlib`) e distingue aritmetica incondizionata `[P]`,
conseguenze condizionate `[C]` e ipotesi aperte `[H]`. Non contiene una prova
incondizionata della congettura di Collatz.

## Ambito $\Delta_{\mathrm{ZFC}}$ e $\Delta_{\mathrm{MK}}$

Tutti gli enunciati appartengono al frammento aritmetico interno
**$\Delta_{\mathrm{ZFC}}$-Logica Ergodica e Diofantea ($\Delta_{\mathbb{N}}$)**.
La verifica meccanica riporta soltanto `propext`, `Classical.choice` e
`Quot.sound` o loro sottoinsiemi. Non viene usata né importata alcuna assunzione
della meta-teoria $\Delta_{\mathrm{MK}}$.

## Tabella completa dei risultati principali

Legenda: `def` = definizione; `[P]` = dimostrato incondizionatamente;
`[C]` = implicazione dimostrata con premesse esplicite; `[H]` = interfaccia
aperta, non teorema.

| Dichiarazione | Stato | Contenuto |
|---|:---:|---|
| `acceleratedStep`, `acceleratedOrbit` | def | Mappa accelerata e sue iterate, equivalenti alla definizione con `Even`. |
| `cycleOdds`, `oddCount` | def | Numero di passi dispari nel prefisso; `oddCount` è l'alias pubblico. |
| `cycleCorrection`, `cycleCorrectionZ` | def | Correzione ricorsiva in `ℕ` e `ℤ`: pari `C'=C`, dispari al tempo `i`: `C'=3C+2^i`. |
| `two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ` | [P] | Identità esatta del prefisso, prima in `ℤ`. |
| `cycle_eq_subZ`, `cycle_eq_sub`, `cycle_eq_sub_real` | [P] | Equazione del ciclo in `ℤ`, `ℕ`, `ℝ`, senza sottrazione naturale circolare. |
| `three_pow_le_two_pow_of_cycle` | [P] | Per un ciclo positivo, `3^S≤2^k`. |
| `cycleCorrection_pos_of_cycleOdds_pos` | [P] | `S≥1` implica `C>0`. |
| `diophantineLambda_pos` | [P] | Con `S≥1`, `Λ(k,S)=2^k-3^S≥1` in `ℤ`. |
| `cycleOdds_pos_of_cycle` | [P] | Un ciclo con `n,k≥1` non può avere `S=0`. |
| `trivial_cycle_from_one` | [P] | `T²(1)=1`, `S=1`, `C=1`. |
| `trivial_cycle_from_two` | [P] | `T²(2)=2`, `S=1`, `C=2`. |
| `single_odd_cycle_values` | [P] | `S=1` dà solo `(n,k,i)=(1,2,0)` oppure `(2,2,1)`. |
| `single_odd_cycle_eq_one_of_odd` | [P] | Se `n` è dispari, `S=1` forza `n=1`. |
| `cycleCorrection_scaled_bound` | [P] | `2^S(C+2^k)≤3^S2^k`, senza sottrazioni. |
| `cycleCorrection_bound` | [P] | `C+2^k≤3^S2^(k-S)`, con `S≤k` dimostrato. |
| `cycle_le_sharp_correction_ratio` | [P] | `n≤3^S2^(k-S)/(2^k-3^S)` in `ℝ`, per cicli con `S≥1`. |
| `cycleCorrection_le` | [P] | Bound ricorsivo semplice `C≤(3^S-1)2^k`. |
| `LogReduction.cycle_log_gap_int` | [P] | `0<k log2-S log3<C/(n3^S)`. |
| `Conditional.logGap_lt_of_cycleEquation` | [P] | La stessa riduzione nella forma addition-only. |
| `LogReduction.naive_log_lt_div_three_false` | [P] | Controesempio alla diversa stima ingenua `log x<x/3`. |
| `NoDivergentOrbitHypothesis` | def/[H] | Ogni orbita positiva è superiormente limitata; non è un teorema. |
| `BakerEffectiveGapHypothesis` | def/[H] | Bound effettivo `C/(max k S+1)^κ ≤ |k log2-S log3|`, con `C,κ∈ℝ`. |
| `NontrivialCycleExclusionBound` | def/[H] | Bound inverso sulla correzione dello stesso witness canonico. |
| `canonicalCycleEquationExtraction` | def | Estrae periodo, `cycleOdds` e `cycleCorrection` da ogni punto `x>2` periodico. |
| `no_nontrivial_cycle_of_diophantine_gap` | [C] | Gap effettivo + exclusion bound ⇒ ogni punto periodico positivo è `1` o `2`. |
| `collatz_global_convergence_of_rigidity` | [C] | No-divergence + gap + exclusion bound ⇒ ogni `n≥1` raggiunge `1`. |
| `Conditional.noDivergent_iff_reachesOne` | [C] | Sotto la classificazione dei soli cicli `{1,2}`, boundedness e reaches-one sono equivalenti. |
| `BoxPointwise` | def | `∀ n≥1, P n`. |
| `boxAsDyadic_of_boxPointwise` | [P] | `BoxPointwise P → BoxAsDyadic P`. |
| `BoxPointwiseTransferHypothesis` | def/[H] | Interfaccia esplicita per l'inversa `BoxAsDyadic P → BoxPointwise P`. |
| `Modal.not_universal_boxPointwise_transfer` | [P] | L'inversa universale è falsa: `P n := n≠2` è un controesempio. |
| `Modal.boxPointwise_of_boxAsDyadic_of_failureDensity` | [C] | Inversa condizionata a una densità positiva uniforme dei fallimenti. |

Il contributo condizionale non afferma che costanti numeriche di Baker siano
state dimostrate. L'esclusione della correzione è richiesta per il medesimo
witness estratto dalla dinamica: quantificare su ogni soluzione intera astratta
includerebbe dilatazioni spurie di `2²n=3n+n`.

## Metodo Eulero–Gauss–Böhm–Sontacchi

1. **Eulero.** La ricorsione `C'=3C+2^i` tiene conto esattamente del `+1` di
   ogni passo dispari. La prima identità è additiva e intera; la differenza è
   dedotta solo successivamente in `ℕ` e `ℝ`.
2. **Gauss.** Per `S=1`, `C=2^i`. Il fattore dispari `2^k-3` divide una potenza
   di due, quindi è `1`; segue `k=2`. Restano due rappresentanti dello stesso
   ciclo accelerato, non soltanto `n=1`. L'ipotesi `Odd n` seleziona il primo.
3. **Bound.** La disuguaglianza scaled è dimostrata per induzione ed è esatta
   sul prefisso tutto dispari. La forma `C+2^k≤3^S2^(k-S)` dà il vincolo su `n`
   attraverso il denominatore diofanteo positivo.
4. **Logaritmi.** Con `x=2^k/3^S>1`, la stima rigorosa `log x<x-1` equivale
   esattamente a `k log2-S log3<C/(n3^S)`. Non serve la falsa scorciatoia
   `log x<x/3`, né una distinzione di casi `Λ=2,3,4`.
5. **Rigidità.** Il gap effettivo produce una disuguaglianza stretta. Solo il
   bound inverso witness-specifico la contraddice. Da qui, sotto [H], segue
   l'assenza di punti periodici esterni a `{1,2}`.
6. **Convergenza.** Un'orbita naturale limitata ripete un valore, quindi entra
   in un punto periodico. Se ogni punto periodico positivo è `1` o `2`, l'orbita
   raggiunge `1`. Boundedness e reaches-one sono quindi equivalenti sotto la
   classificazione.
7. **Modali.** La direzione puntuale→diadica è immediata. L'inversa generale è
   falsa perché una proprietà può avere densità uno e fallire su un insieme
   eccezionale non vuoto, anche se tutte le orbite sono limitate.

## Verifica

Dalla radice del progetto:

```bash
lake build Collatz
lake env lean Collatz/Level3_DiophantineRigidity/CollatzDiophantineRigidity.lean
python3 Collatz/Level3_DiophantineRigidity/verify.py
python3 Collatz/Level3_DiophantineRigidity/checks/recompute.py
```

Esito: **0 errori, 0 warning, 116/116 report assiomatici standard**.
`lake build Collatz` completa 8709 job; la build completa del progetto ne
completa 8721. I test esaustivi coprono 270 prefissi e 38 prefissi chiusi.

- [Tabella reale degli assiomi](VERIFICATION.md)
- [Resoconto dei tre livelli](proof.md)
- [Log Lean](checks/build.log)
- [Log Lake](checks/lake-build.log)
- [Test finiti](checks/recompute.log)

Per rigenerare il modulo dai componenti verificati:

```bash
python3 Collatz/Level3_DiophantineRigidity/work/assemble.py
python3 Collatz/Level3_DiophantineRigidity/verify.py
```

## Sintesi dei tre livelli

- **Livello 1:** biiezione dei prefissi, prodotto di Eulero, Bernoulli e
  `terras_density` (159/159).
- **Livello 2:** entropia, code binomiali e decadimento sub-lineare di Korec
  con gap entropico (156/156).
- **Livello 3:** equazione esatta dei cicli, riduzione logaritmica e catena
  condizionale dalla rigidità alla convergenza (116/116).
