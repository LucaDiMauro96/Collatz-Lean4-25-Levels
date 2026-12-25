# Collatz — Livello 8: architettura maestra

Modulo autonomo Lean 4/Mathlib che raccoglie i proof term dei livelli precedenti e aggiunge le equivalenze canoniche,
la chiusura condizionata diofantea/Lyapunov e un record gerarchico verificato dal kernel. **Non dimostra la congettura
di Collatz in modo incondizionato.** I sorgenti dei Livelli 1–7 non sono modificati. Il percorso effettivo del Livello 1
è `Collatz/Level1_TerrasDensity/Standalone/CollatzDeltaErgodic.lean`.

## Convenzioni di stato

- **[P]**: risultato dimostrato in ZFC, senza premesse aperte non scaricate.
- **[C]**: implicazione o equivalenza dimostrata con tutti gli input espliciti.
- **[H]**: problema aperto; nessun abitante viene costruito.
- **[X]**: controesempio o controllo che delimita un'inferenza.
- **[L]**: fonte bibliografica, distinta dalla prova Lean.

## Panoramica degli otto livelli

| Livello | Contenuto | Stato |
|---|---|---|
| **1 — Terras** | Biiezione modulo `2^k`, misura di Bernoulli, `terras_density` | **[P]**, 159/159 |
| **2 — Korec** | `binaryShannonEntropy`, decadimento sublineare e `BoxAsDyadic` | **[P]**, 156/156 |
| **3 — Rigidità diofantea** | Böhm–Sontacchi, classificazione `S=1`, riduzione logaritmica | **[P]/[C]**, 116/116 |
| **4 — Ponte 2-adico** | Torre `ZMod (2^k)`, `Coherent2AdicInt`, programma finitario | **[P]/[C]**, 386/386 |
| **5 — Frontier architecture** | `Nat.size`, cassetto `i+p≤2^L`, riduzioni | **[P]/[C]/[H]**, 345/345 |
| **6 — Frazioni continue** | Legendre, convergenti, periodi `k≤12`, bilancio dei riporti | **[P]/[C]/[H]**, 334/334 |
| **7 — Penultimate bridge** | Periodi `k≤19`, cutoff 572, Carry ↔ Level 8, Baker + Sharp Comparison | **[P]/[C]/[H]**, 245/245 |
| **8 — Master architecture** | Standard ↔ Accelerated, master equivalences, chiusura condizionata e record | **[P]/[C]/[H]**; non abita la congettura |

## 1. Le due formulazioni canoniche [P]

`AcceleratedCollatzConjecture` è

```lean
∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1
```

e `StandardCollatzConjecture` è

```lean
∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, standardStep^[m] n = 1
```

`standardStep` è la formula ordinaria chiamata `collatzStep` nel Livello 1. `acceleratedCollatz_iff_standardCollatz`
dimostra l'equivalenza esatta in ZFC.

Ogni passo accelerato pari costa un passo standard; ogni passo dispari costa la coppia `x ↦ 3x+1 ↦ (3x+1)/2`.
La vista inversa distingue uno stato accelerato dallo stato intermedio dopo un passo dispari standard. Il secondo caso
non può valere `1`. Ne segue che un arrivo a `1` in una formulazione produce un arrivo nell'altra.

Controlli kernel: `3` raggiunge `1` in 7 passi standard e 5 accelerati; il ciclo banale dura 3 passi standard e 2
accelerati. Zero resta fisso in entrambe le mappe.

## 2. Master equivalences [P]

`collatz_master_equivalences` dimostra:

1. `AcceleratedCollatzConjecture ↔ CarryOverflowNonPersistence`;
2. `AcceleratedCollatzConjecture ↔ GlobalOrbitBounded ∧ OnlyTrivialPositiveCycles acceleratedStep`;
3. `AcceleratedCollatzConjecture ↔ BoxPointwise (fun n => ∃ m, acceleratedOrbit n m = 1)`.

Per Carry, la discesa stretta positiva dà l'arrivo a `1` per induzione ben fondata; viceversa, l'arrivo a `1` fornisce
un testimone di discesa. Quindi Carry non è un risultato parziale più debole della conclusione.

Per boundedness + cicli banali, un'orbita limitata ha una ripetizione finita, quindi incontra un punto periodico; la
positività e l'esclusione dei cicli lo identificano come `1` o `2`. Viceversa, l'arrivo a `1` limita il prefisso e la
coda `1 ↔ 2`.

`BoxPointwise P` è esattamente `∀ n, 0 < n → P n` (equivalentemente `1 ≤ n`): la quarta forma è la stessa conclusione
accelerata, non un principio modale aggiuntivo o metateorico.

## 3. Chiusura diofantea e discesa [C]/[H]

Il teorema `collatz_of_diophantine_and_descent_frontier` ha due gruppi di input:

### `cycles`

- `EffectiveBakerLogLinearTail c kappa 19`;
- `SharpCorrectionComparison c kappa ResidualLargeCycleData`.

`ResidualLargeCycleData` richiede `NontrivialLargeCycleData` e `S ≠ 1`, dove `NontrivialLargeCycleData` contiene
`n≥3`, `19<k`, ritorno effettivo e `S=cycleOdds n k`. Lower bound, upper bound e confronto condividono quindi lo stesso
testimone effettivo:

```text
c/k^κ ≤ Δ < SharpLinearUpper n k S ≤ c/k^κ
```

è una contraddizione. Baker da solo non basta.

I casi `k≤19` e `S=1` sono invece **[P]**: il certificato `Fin 573 × Fin 20` copre 10.830 orbite non banali, con cutoff
affine ottimale 572, e la classificazione one-odd conserva i due rappresentanti `(1,2,0)` e `(2,2,1)`.

### `divergence`

`LyapunovFrontier` contiene **entrambe** le proposizioni aperte:

- `DiophantineFinitePrefixRigidity`, che fornisce `HasOddFrequencyLimSupBelow n thetaCrit` per `n>1`;
- `LyapunovDescentHypothesis`, che trasforma quella frequenza in `∃N≥1, acceleratedOrbit n N < n`.

La premessa di frequenza non viene cancellata: rigidità alimenta Lyapunov e produce discesa stretta. La boundedness
segue per induzione forte; boundedness + esclusione dei cicli dà l'arrivo a `1`.

Infine `acceleratedCollatz_iff_standardCollatz` trasporta la conclusione alla forma standard. Nessuna assunzione
metateorica `Δ_MK` è usata.

### Ridondanza esplicita

`accelerated_of_legacy_rigidity_and_lyapunov` dimostra che rigidità + Lyapunov bastano da sole per la conclusione
accelerata. Baker/Sharp sono quindi ridondanti nella chiusura combinata, pur avendo contenuto autonomo per
`OnlyTrivialPositiveCycles`. Non vengono presentati come condizioni necessarie.

## 4. Record gerarchico verificato [P]

`DeltaZFC_Collatz_Hierarchy` non è una collezione di etichette `Prop`: è un `Type` i cui campi sono abitati da proof term già
elaborati nel modulo:

| Campo | Contenuto effettivo |
|---|---|
| `terras_density` | `CollatzDeltaErgodic.terras_density` |
| `korec_density_one` | `CollatzSublinearEntropy.korec_dyadic_density_one` |
| `boehm_sontacchi` | Identità intera del core del Livello 3 |
| `coherent_2adic_witness` | Un testimone `Coherent2AdicInt`, `natTo2Adic 1` |
| `constructive_pigeonhole` | `i+p≤2^L` da `CollatzLevel5Bounded` |
| `legendre_criterion` | `CollatzContinuedFractions.legendre_of_exact_hypothesis` |
| `small_period_19` | `CollatzLevel7FiniteKernel.smallPeriod19_fin_certificate` |
| `standard_equivalence` | `acceleratedCollatz_iff_standardCollatz` |
| `master_equivalences` | `collatz_master_equivalences` |
| `conditional_frontier_closure` | Chiusura universale dai due gruppi aperti |

Il record non contiene un abitante di `DiophantineDescentFrontier`: solo l'implicazione condizionata. Una struttura con
campi `terras_density : Prop` o `collatz_certificate : Prop` non dimostrerebbe nulla; qui ogni campo è una prova.

Il modulo include i proof term completi dei Livelli 1, 2, 4, 5, 6 e 7, più il core del Livello 3 già presente nel
Livello 6 per evitare ridefinizioni duplicate. Non importa quei livelli: l'unico import è `Mathlib`.

## 5. Confini che non vengono nascosti

- Il certificato finito non copre `k>19` o grandi periodi con denominatore ridotto piccolo.
- `S=1` non implica che il punto iniziale sia `1`: il secondo rappresentante è essenziale; la conclusione `n=1` richiede
  anche l'ipotesi che il punto iniziale sia dispari.
- Baker senza confronto non esclude i cicli. La famiglia astratta non è un ciclo effettivo.
- La rigidità è un terzo enunciato aperto visibile dentro il ramo divergenza, non una conseguenza di Baker o Carry.
- Rigidità + Lyapunov sono sufficienti da soli per Level 8; Baker/Sharp non sono necessari nel teorema combinato.
- Carry è già equivalente a Level 8, quindi non è un'independente riduzione parziale.
- Terras e Korec sono risultati di densità, non prove puntuali; il cassetto da solo non esclude cicli né produce `1`.
- Zero non raggiunge `1`, quindi il dominio positivo è essenziale.

## 6. Verifica e riproduzione

Misurazioni finali:

- build diretta senza diagnostici;
- `lake build Collatz`: **8.714 job**;
- `lake build`: **8.726 job**;
- **1.878/1.878** report pubblici con soli assiomi standard, più 10 dichiarazioni private coperte dalla build;
- **59.687** assertion indipendenti;
- gate Siege **`PROVED #8`**;
- tabella completa `#print axioms`, inclusi `@[simp]` e nomi con apostrofo.

Dalla radice del repository:

```bash
python3 Collatz/Level8_CompleteCollatzConjecture/work/assemble.py
lake env lean Collatz/Level8_CompleteCollatzConjecture/CollatzMasterArchitecture.lean
lake build Collatz
lake build
python3 Collatz/Level8_CompleteCollatzConjecture/work/audit_source.py
python3 Collatz/Level8_CompleteCollatzConjecture/work/generate_axioms.py
lake env lean Collatz/Level8_CompleteCollatzConjecture/checks/Axioms.lean
python3 Collatz/Level8_CompleteCollatzConjecture/work/check_axioms.py
python3 Collatz/Level8_CompleteCollatzConjecture/work/independent_checks.py
```

Per gli hash, dalla directory del livello:

```bash
sha256sum -c checks/SHA256SUMS
```

`VERIFICATION.md` contiene la tabella assiomatica completa; `proof.md` riporta il gate e l'argomento pulito. L'unico
risultato finale rivendicato è l'architettura e le equivalenze effettivamente dimostrate, non la congettura aperta.
