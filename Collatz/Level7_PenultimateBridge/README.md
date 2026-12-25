# Collatz — Livello 7: ponte penultimo, con audit dei limiti

Modulo autonomo Lean 4/Mathlib per bound diofantei sharp, certificazione kernel fino al periodo 19, bilancio dei
riporti e chiusura condizionata verso Level 8. **Non dimostra la congettura di Collatz in modo incondizionato.** I
sorgenti dei Livelli 1–6 non sono modificati. Il percorso effettivo del Livello 1 è
`Collatz/Level1_TerrasDensity/Standalone/CollatzDeltaErgodic.lean`.

## Due risultati di audit che delimitano il programma

1. **Il lower bound di Baker non basta.** Il bound di correzione fornisce un upper bound sharp, ma questo può crescere
   esponenzialmente. Una famiglia infinita di dati affini soddisfa tutte le ipotesi scalari e ogni fissata minorazione
   polinomiale su una coda. Per escludere i cicli serve `SharpCorrectionComparison` sullo **stesso ciclo effettivo**,
   oppure un'altra esclusione residua esplicita. I dati astratti non sono cicli di Collatz.
2. **Carry è equivalente a Level 8.** La discesa stretta dimostra l'arrivo a `1` per induzione ben fondata; viceversa,
   l'arrivo a `1` fornisce il testimone Carry. Quindi i due campi del ponte non sono principi minimali indipendenti e il
   campo Baker è ridondante nel teorema centrale. Il modulo dimostra questa equivalenza invece di nasconderla.

Di conseguenza `level7_penultimate_implies_level8` è una riduzione condizionata corretta, ma non una compressione
epistemica della congettura in due principi più deboli.

## Mappa dei livelli

| Livello | Contenuto effettivo | Stato e frontiera |
|---|---|---|
| **1 — Terras** | Prefissi modulo `2^k`, misura di Bernoulli, `terras_density` | **[P]**, 159/159 report |
| **2 — Korec** | Entropia binaria e decadimento sublineare | **[P]**, 156/156 report |
| **3 — Rigidità diofantea** | Identità di Böhm–Sontacchi, `S=1`, riduzione logaritmica | **[P]/[C]**, 116/116 report |
| **4 — Ponte 2-adico** | Stati coerenti e programma finitario positivo | **[P]/[C]**, 386/386 report |
| **5 — Frontier architecture** | `Nat.size`, cassetto e riduzioni | **[P]/[C]/[H]**, 345/345 report |
| **6 — Frazioni continue** | Legendre, ridotte, periodi `k≤12`, bilancio dei riporti | **[P]/[C]/[H]**, 334/334 report, Siege `PROVED #11` |
| **7 — Penultimate bridge** | Sharp delta, periodi `k≤19`, Carry e ponte a due campi | **[P]/[C]/[H]**; i limiti sopra restano espliciti |
| **8 — Complete Collatz** | `∀ n, 1 ≤ n → ∃ m, acceleratedOrbit n m = 1` | Solo conclusione condizionata, mai abitata |

## Convenzioni

- **[P]**: enunciato o costruzione dimostrata in ZFC, senza premesse esterne non scaricate.
- **[C]**: implicazione dimostrata con tutti gli input espliciti.
- **[H]**: principio aperto o interfaccia; nessun abitante viene costruito.
- **[X]**: controesempio a un'inferenza, non necessariamente a Collatz.
- **[L]**: fonte esterna; non è una formalizzazione Lean.

## 1. Forma logaritmica e bound sharp [P]

`cycleLogForm k S` è `k*log 2 − S*log 3`. Per `n≥3`, `3^S<2^k`, `n(2^k−3^S)=C` e
`C+2^k≤3^S2^(k−S)`, il modulo dimostra

```text
Δ ≤ log(1 + (2^(k−S)−1)/(n+1))
  ≤ log((2^(k−S)+3)/4),

Δ < (2^(k−S)−1)/(n+1) ≤ (2^(k−S)−1)/4.
```

La stima retaining-`n` è equivalente al bound di correzione, con il caso di uguaglianza certificato. La versione con
solo `k,S` non richiede il minimo del ciclo, ma non è piccola in senso polinomiale.

Per `(n,k,S,C)=(3,2t,t,3(4^t−3^t))`, `t≥3`, tutte le ipotesi aritmetiche valgono e `Δ=t log(4/3)>t/5`. Per ogni
`c>0`, `κ : ℕ` e `K0`, una coda soddisfa `c/(2t)^κ<Δ`. Finite exclusion e Baker non producono quindi una contraddizione
su questi dati. Il caso esplicito `c=κ=1` è anche un'istanza del formato reale del brief e basta a bloccare l'inferenza
generica. Non è un ciclo effettivo né un controesempio a Collatz.

`SharpCorrectionComparison` enuncia il confronto aggiuntivo `U(k,S)≤c/k^κ` per dati ammissibili effettivi.
`no_gap_of_sameWitnessComparison` dimostra la contraddizione solo quando lower bound, upper bound e confronto condividono
il testimone.

## 2. Baker–Rhin, condizionato [C]/[H]/[L]

- `exp_neg_mul_one_add_log`: `exp(−A(1+log B))=exp(−A)/B^A` per `B>0`.
- `effectiveTail_of_exponential`: da un input di forma Matveev al lower bound polinomiale, senza esclusione finita.
- `effectiveTail_of_oddCount`: normalizza un lower bound in `S` a uno in `k` sotto l'ipotesi `r*S≤k`.
- `rhin_normalizing_constant`: identità esponenziale esatta; non identifica la costante normalizzata con `1`.

`EffectiveBakerLogLinearBound K0 c kappa` contiene `K0≥12`, `c>0`, `kappa>0`, il lower bound richiesto e
`FinitePositiveCycleExclusion K0` sull'orbita effettiva. Non contiene `OnlyTrivialPositiveCycles` e non gli viene
attribuita quella conclusione.

Matveev e Simons–de Weger sono documentati in `work/BakerRhinSources.md`. Rhin e Baker originali non sono dichiarati
letti integralmente; nessuna costante non verificata viene loro attribuita. Le fonti non sono importate né asserite
come teoremi Lean.

## 3. Certificato kernel fino a 19 [P]

Il bound affine subtraction-free dà il cutoff ottimale `n≤572` per `1≤k≤19`. Il caso estremo è `(k,S)=(16,10)` con
`3713600/6487`; il testimone `572` soddisfa i dati, mentre il candidato forzato `573` fallisce.

`smallPeriod19_fin_certificate` usa `decide` ordinario su `Fin 573 × Fin 20`, coprendo **10.830 casi** con `3≤n≤572`
e `1≤k≤19`. Ogni ritorno positivo in quel range conclude `n=1∨n=2`; il periodo non deve essere minimale. Nulla è
rivendicato per `k≥20` o per grandi periodi il cui rapporto ridotto abbia denominatore piccolo.

Il controllo `2^19<3^12` dà il segno opposto per `12/19`. Il modello `(3,5,3,15)` separa dati affini validi da
parametri dell'orbita effettiva: l'orbita vale `1`, con due passi dispari e correzione `5`.

`finitePositiveCycleExclusion_19` trasferisce il certificato all'interfaccia del ponte, senza costruire il lower bound
numerico di Baker.

## 4. Cancellazione e overflow [P]

Il modulo riprova autonomamente

```text
size(orbit n k) + k + N = size n + 2*S,
size(orbit n k) + k ≤ size n + 2*S.
```

Quindi:

- `2*S<k → size(orbit n k)<size n`;
- se nessun prefisso positivo diminuisce la taglia, `k≤2*S_k`;
- con il conteggio `N` dei nonoverflow, `k+N≤2*S_k`;
- scrivendo `k=E+S` e `S=O+N`, si ottiene `E≤O`: i passi pari sono al più gli overflow dispari.

L'ultima è una condizione di compensazione sul prefisso, non un teorema di densità asintotica o di discesa. Un modello
astratto crescente soddisfa tutte le disuguaglianze di densità senza mai scendere.

## 5. Carry e boundedness [C]/[H]

`CarryOverflowNonPersistence` richiede, per ogni `n≥3`, un tempo `1≤k` con una diminuzione di `Nat.size` oppure del
valore. La prima alternativa implica la seconda per monotonia di `Nat.size`.

Seguono:

- `strictDescent_of_carryOverflowNonPersistence`, con `2↦1` calcolato;
- `carryOverflowNonPersistence_bounded`, boundedness di ogni orbita positiva per induzione forte;
- `carryOverflowNonPersistence_implies_level8`, arrivo diretto a `1` per induzione forte;
- `carryOverflowNonPersistence_iff_level8`, l'equivalenza completa.

L'induzione concatena il tempo di discesa con il tempo fornito dall'ipotesi sul valore più piccolo. Boundedness e
cassetto sono quindi disponibili ma non necessari per Level 8.

## 6. Ponte a due campi [C]/[H]

`PenultimateCollatzBridge K0 c kappa` ha esattamente:

```lean
baker_cycle_exclusion : EffectiveBakerLogLinearBound K0 c kappa
carry_descent : CarryOverflowNonPersistence
```

Il teorema centrale è

```lean
level7_penultimate_implies_level8 :
  PenultimateCollatzBridge K0 c kappa → Level8_CompleteCollatzConjecture
```

La prova usa `carry_descent`. `penultimateCollatzBridge_iff` dimostra inoltre

```text
PenultimateCollatzBridge ↔ EffectiveBakerLogLinearBound ∧ Level8.
```

Quindi il teorema è corretto ma il secondo campo è già la conclusione in forma equivalente. Il modulo non afferma che i
due campi siano indipendenti o che il primo elimini i cicli senza un confronto aggiuntivo.

## 7. Assorbimento dei cinque obblighi legacy [C]

I cinque obblighi non sono cinque campi del `Level6_DiophantineContinuedFractionInput`, che contiene solo la rigidità
dei prefissi. Sono i tre campi ciclo del vecchio Level 7 più i due campi dentro `NonoverflowLyapunovInput`.

`legacyObligations_of_penultimate` costruisce:

1. esclusione small-height;
2. esclusione large-height convergente;
3. esclusione large-height non-convergente;
4. discesa senza overflow;
5. discesa nel caso overflow.

Le esclusioni seguono da Carry → Level 8 → `OnlyTrivialPositiveCycles`; le discese seguono direttamente da Carry e
ignorano le premesse di frequenza/overflow. La rigidità dei prefissi non è dimostrata: diventa superflua su questa
strada. Small-height non viene identificato con small-period.

## Tabella delle interfacce principali

| Nome | Tipo | Stato |
|---|---|---|
| `cycleLogForm` | `def`/`abbrev` | definizione |
| `cycleLogForm_le_sharp_upper` | bound height-free | **[P]** |
| `SharpCorrectionComparison` | confronto sullo stesso testimone | **[H]**, non abitato |
| `smallPeriod19_fin_certificate` | `Fin 573 × Fin 20` | **[P]**, nessun assioma |
| `CarryOverflowNonPersistence` | principio di discesa | **[H]**, equivalente a Level 8 |
| `carryOverflowNonPersistence_bounded` | boundedness positiva | **[C]** |
| `carryOverflowNonPersistence_iff_level8` | equivalenza | **[P]** |
| `PenultimateCollatzBridge` | due campi aperti | **[H]** |
| `level7_penultimate_implies_level8` | chiusura condizionata | **[C]** |
| `penultimateCollatzBridge_iff` | dipendenza esatta | **[P]** |
| `legacyObligations_of_penultimate` | cinque obblighi legacy | **[C]** |

## Verifica e riproduzione

Misurazioni: build diretta senza diagnostici, `lake build Collatz` a **8.713 job**, `lake build` a **8.725 job**,
**245/245** report pubblici con soli assiomi standard, **15.299** assertion indipendenti e gate Siege **`PROVED #11`**.

Dalla radice del repository:

```bash
python3 Collatz/Level7_PenultimateBridge/work/assemble.py
lake env lean Collatz/Level7_PenultimateBridge/CollatzPenultimateBridge.lean
lake build Collatz
lake build
python3 Collatz/Level7_PenultimateBridge/work/audit_source.py
python3 Collatz/Level7_PenultimateBridge/work/generate_axioms.py
lake env lean Collatz/Level7_PenultimateBridge/checks/Axioms.lean
python3 Collatz/Level7_PenultimateBridge/work/check_axioms.py
python3 Collatz/Level7_PenultimateBridge/work/independent_checks.py
```

Per gli hash, dalla directory del livello:

```bash
sha256sum -c checks/SHA256SUMS
```

`VERIFICATION.md` contiene la tabella assiomatica completa; `proof.md` riporta il gate e l'argomento pulito. I risultati
finiti non vengono estesi a periodi arbitrari e nessun input aperto viene presentato come dimostrato.
