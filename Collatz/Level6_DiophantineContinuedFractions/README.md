# Collatz — Livello 6: rigidità diofantea e frazioni continue

Modulo autonomo Lean 4/Mathlib dedicato ai bound di correzione, al criterio di Legendre, alle prime ridotte di
`log 2 / log 3`, all'esclusione dei piccoli periodi, al bilancio dei riporti e a un ponte condizionato fra i Livelli
6, 7 e 8. **Non dimostra la congettura di Collatz in modo incondizionato.** I sorgenti dei Livelli 1–5 non sono
modificati. Il percorso effettivo del Livello 1 è
`Collatz/Level1_TerrasDensity/Standalone/CollatzDeltaErgodic.lean`.

Verifica finale: build diretta senza diagnostici, `lake build Collatz` a 8.712 job, `lake build` a 8.724 job,
334/334 report pubblici con soli assiomi standard, 59.879 assertion indipendenti e gate Siege **`PROVED #11`**.
Questi esiti riguardano il modulo e le riduzioni dichiarate, non la soluzione incondizionata della congettura.

## Convenzioni di stato

- **[P]**: risultato dimostrato nel modulo, senza ipotesi esterne non scaricate.
- **[C]**: chiusura condizionata, con tutte le premesse visibili nell'enunciato.
- **[H]**: interfaccia o campo ancora aperto; non ne viene costruito un abitante.
- **[X]**: controesempio che delimita un'inferenza non valida.
- **[L]**: riferimento bibliografico, distinto dalla verifica Lean.

## Catena dei livelli

| Livello | Contenuto effettivo | Frontiera |
|---|---|---|
| **1 — Terras** | Densità dei prefissi modulo `2^k` | **[P]** risultato finito/diadiaco |
| **2 — Korec** | Entropia binaria e decadimento sublineare | **[P]** risultato asintotico su blocchi |
| **3 — Rigidità diofantea** | Equazione di Böhm–Sontacchi e riduzione logaritmica | **[P]/[C]**; non esclude ogni ciclo |
| **4 — Ponte 2-adico** | Stati coerenti e programmi finitari positivi | **[P]/[C]** con premesse esplicite |
| **5 — Frontier architecture** | Dinamica di `Nat.size`, cassetto e riduzioni di frontiera | **[H]** rigidità, Lyapunov e cicli restano distinti |
| **6 — Frazioni continue** | Bound esatti, ridotte certificate, piccoli periodi e riporti | **[P]/[C]/[H]**, contenuto di questo modulo |
| **7 — Penultimate bridge** | Tre esclusioni complementari e due rami Lyapunov | **[H]** nessun campo è abitato |
| **8 — Complete Collatz** | `∀ n, 1 ≤ n → ∃ m, acceleratedOrbit n m = 1` | Segue soltanto da `level6_and_level7_implies_level8` **[C]** |

## Risultati principali

### 1. Correzione e criterio di Legendre [P]/[C]

Con `θ = log 2 / log 3` e `Δ = k log 2 − S log 3`, l'equazione intera del ciclo dà

```text
θ − S/k = Δ/(k log 3),
|θ − S/k| < C/((n 3^S)(k log 3)).
```

Il teorema installato è `Real.exists_convs_eq_rat`. Il denominatore ridotto soddisfa `q.den ≤ k`, quindi non serve
un'ipotesi di coprimalità. La soglia generale sufficiente è

```text
2*k*C < n*3^S*log 3.
```

Poiché la stima del gap è stretta, basta anche la variante non stretta `2*k*C ≤ n*3^S*log 3`. Il bound con numeratore
uno e la soglia `n > 2*k/log 3` sono disponibili soltanto con un dato indipendente come `C ≤ 3^S`.

I controesempi kernel `(n,k,S,C) = (2,4,2,14)` e `(1,8,4,175)` mostrano che né il bound sharp del Livello 3 né la
minimalità del punto iniziale implicano `C ≤ 3^S`. Il dato astratto `(12,5,3,60)` esclude anche una riparazione basata
soltanto su una soglia di altezza. Nella letteratura classica il numeratore generale è `m/x_min`, dove `m` conta i
minimi locali: non il periodo, non `S` e non un arbitrario punto iniziale.

Un'altra condizione sufficiente, senza `C ≤ 3^S` e senza soglia su `n`, è

```text
2*k*(2^k − 3^S) ≤ 3^S*log 3.
```

Sull'equazione esatta `C = n*(2^k − 3^S)` l'altezza si cancella. La condizione è vera per `5/8`, `306/485` e
`15601/24727`, ma falsa per `0/1`, `1/2` e `41/65`; questi ultimi non sono esclusi, semplicemente richiedono la
certificazione diretta delle ridotte.

### 2. Frazioni continue certificate [P]

Il prefisso certificato dei quozienti parziali è

```text
[0, 1, 1, 1, 2, 2, 3, 1, 5, 2, 23].
```

Le ridotte agli indici `0,…,10` sono

```text
0/1, 1/1, 1/2, 2/3, 5/8, 12/19,
41/65, 53/84, 306/485, 665/1054, 15601/24727.
```

La prova valuta direttamente `GenContFract.of` e `convs`; i bracket interi `3^15601 < 2^24727` e
`2^50508 < 3^31867` sono verificati con `decide` ordinario. Non si usa `native_decide` e non si applica il test
sufficiente di Legendre nei tre casi in cui esso fallisce.

### 3. Piccoli periodi [P]

Il bound sharp di correzione implica `n ≤ 150` per ogni orbita positiva chiusa con `1 ≤ k ≤ 12`; il rapporto massimo è
`1944/13` a `(k,S)=(8,5)`. Un certificato `decide` copre tutte le 1.776 coppie con `3 ≤ n ≤ 150` e `1 ≤ k ≤ 12`.
Ne segue:

```text
0 < n → 0 < k → k ≤ 12 → acceleratedOrbit n k = n → n = 1 ∨ n = 2.
```

Il periodo non deve essere minimale. Nulla è rivendicato per `k ≥ 13`; piccola altezza e piccolo periodo restano
concetti distinti.

### 4. Bilancio dei riporti [P]

Per `n > 0`, con `S = cycleOdds n k` e `N = oddNonoverflows n k`:

```text
size(T^k n) + k + N = size n + 2*S.
```

Conseguenze:

- `size(T^k n) + k ≤ size n + 2*S`;
- l'uguaglianza vale esattamente quando ogni passo dispari del prefisso ha overflow;
- se nessun passo dispari ha overflow, `size(T^k n) + k = size n + S`.

Gli enunciati sono additivi e non usano sottrazione naturale troncata. Zero è un controesempio alla versione priva di
positività. Il passo dispari a `n=3` mostra che un'ipotesi globale di non-overflow sarebbe falsa.

### 5. Correzione ottima [P]

Per parole di parità finite, entrambi i bound di correzione del Livello 3 sono ottimali. L'uguaglianza è equivalente a
`OddSuffix`, cioè a una parola con prefisso pari e suffisso dispari. `suffixFrom_eval` dà `S = r` e
`C + 2^(d+r) = 3^r*2^d`. Un passo pari dopo una correzione positiva rende la disuguaglianza stretta.

Per un'orbita chiusa positiva con `S > 0`, il termine `2^k/Λ` è conservato:

```text
n + 2^k/Λ ≤ 3^S*2^(k−S)/Λ,   Λ = 2^k − 3^S.
```

Il prefisso reale `12 → 6 → 3 → 5 → 8` ha `C = 20 > 9` e realizza l'uguaglianza di correzione, ma non è un ciclo.

### 6. Architettura Livello 6 + Livello 7 → Livello 8 [C]/[H]

Il nuovo input del Livello 6 contiene soltanto `DiophantineFinitePrefixRigidity`, senza riusare una vecchia esclusione
completa dei cicli. `Level7_PenultimateBakerConvergentBridge H` espone:

1. esclusione dei cicli di piccola altezza;
2. esclusione dei cicli di grande altezza con rapporto di periodo convergente;
3. esclusione del residuo di grande altezza non convergente;
4. discesa Lyapunov nel caso senza overflow dispari;
5. discesa Lyapunov nel caso complementare con overflow.

Le tre esclusioni coprono tutti i punti periodici positivi tramite una suddivisione esplicita. I due rami Lyapunov danno
discesa stretta; l'induzione ben fondata dà boundedness; il cassetto dà ripetizione finita; l'esclusione dei cicli e
`T(2)=1` danno l'arrivo a `1`. Zero è escluso dal dominio perché la sua orbita è fissa.

Nessun abitante dei campi aperti è costruito. Il teorema `level6_and_level7_implies_level8` è quindi una riduzione
condizionata, non una soluzione della congettura.

## File

- `CollatzContinuedFractions.lean`: modulo autonomo con il solo `import Mathlib`.
- `VERIFICATION.md`: build, controlli, limiti e tabella completa degli assiomi.
- `proof.md`: stato Siege e copia pulita dell'argomento.
- `work/components/`: componenti matematici verificati.
- `work/assemble.py`, `work/Integration.txt`: generazione riproducibile del modulo.
- `work/independent_checks.py`: ricomputazione finita indipendente.
- `checks/`: manifest, log, controlli Siege e `SHA256SUMS`.

## Riproduzione

Dalla radice del repository:

```bash
python3 Collatz/Level6_DiophantineContinuedFractions/work/assemble.py
lake env lean Collatz/Level6_DiophantineContinuedFractions/CollatzContinuedFractions.lean
lake build Collatz
lake build
python3 Collatz/Level6_DiophantineContinuedFractions/work/audit_source.py
python3 Collatz/Level6_DiophantineContinuedFractions/work/generate_axioms.py
lake env lean Collatz/Level6_DiophantineContinuedFractions/checks/Axioms.lean
python3 Collatz/Level6_DiophantineContinuedFractions/work/check_axioms.py
python3 Collatz/Level6_DiophantineContinuedFractions/work/independent_checks.py
```

Per verificare gli hash, dalla directory di questo livello:

```bash
sha256sum -c checks/SHA256SUMS
```

I risultati misurati e i comandi con log sono riportati in `VERIFICATION.md`.
