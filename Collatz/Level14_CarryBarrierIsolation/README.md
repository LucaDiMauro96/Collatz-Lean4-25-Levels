# Level 14 — Carry Barrier Isolation

Sviluppo autonomo Lean 4.33.1/Mathlib del taglio posizionale, della barriera `00`, della semantica delle isole binarie, di una contrazione finita del potenziale e della chiusura condizionale al drift. I Livelli 1–13 restano sigillati; non è iniziato alcun lavoro sui Livelli 15 o 16.

## Stato matematico

Il modulo `CollatzCarryBarrier.lean` dimostra in ZFC, usando soltanto gli assiomi standard `propext`, `Classical.choice`, `Quot.sound`:

- la decomposizione posizionale di `3*n+1` e `carry_p ∈ {0,1,2}`;
- `double_zero_blocks_carry_cascade`, con formula esatta dei bit alti;
- `bitIslands n = 0 ↔ n = 0` e la correzione `bitIslands n+n%2 = 2*maximalOneRuns n`;
- per ogni `3 ≤ n < 16384`, un tempo `1 ≤ k ≤ 15*Nat.size n` con stretta diminuzione di
  `barrierPotential n = Nat.size n+Nat.popCount n+bitIslands n`;
- `collatzConjectures_of_barrierPotentialDrift`, **solo** assumendo `UniformNegativeDrift barrierPotential`.

Il modulo non dimostra il drift uniforme, non dimostra Collatz e non deduce discesa di valore dal calo del potenziale.

## Il teorema `00`: significato e limite

Siano `q=2^p`, `hi=n/q`, `lo=n%q`, `c=(3*lo+1)/q` e `r=(3*lo+1)%q`. La formula posizionale è

$$3n+1=(3hi+c)q+r,\qquad c\le2.$$

Se `n` è dispari, `p≥1` e `(n/q)%4=0`, scrivendo `hi=4u` si ottiene

$$3n+1=2^{p+2}(3u)+(c2^p+r),\qquad c2^p+r<2^{p+2}.$$

Quindi `(3hi+c)/4=3u` e per ogni `j≥p+2`

$$(3n+1).testBit(j)=(3u).testBit(j-(p+2)).$$

Il corollario `double_zero_high_testBit_independent` confronta due input con lo stesso `u`: i loro bit alti coincidono anche se i residui bassi differiscono. Questo è il preciso significato locale di «il carry non attraversa la barriera».

Non è un teorema su tutta l'orbita accelerata. A `p=2`, 17 e 19 soddisfano le premesse e hanno lo stesso quoziente alto nel primo passo affine, ma al tempo accelerato due valgono rispettivamente 13 e 44, con bit 5 differente. Un passo dispari accelerato include anche la divisione per due e richiede quindi nuove premesse a ogni iterazione.

## Isole, transizioni e potenziale

La definizione locale necessaria in questa toolchain è

```lean
def Nat.popCount (n : Nat) : Nat := n.bits.count true
```

e `bitIslands n := Nat.popCount (n ^^^ (n >>> 1))`. Quest'ultimo valore è il peso della parola di Gray, cioè il numero di transizioni fra bit adiacenti, incluso il passaggio dal bit più significativo allo zero implicito. **Non coincide in generale con il numero di run massimali di uno.** Se `r=maximalOneRuns n`, il teorema dimostra

$$bitIslands(n)+(n\bmod2)=2r.$$

Quindi `t=2r` per `n` pari e `t+1=2r` per `n` dispari. Sono inoltre dimostrati la formula puntuale XOR/`testBit`, le ricorrenze per `2n` e `2n+1`, `t≤2*popCount n` e `t≤Nat.size n`.

Il potenziale finito scelto dopo l'audit è `P=size+popCount+bitIslands`. `popCount` da solo fallisce a 4 e `bitIslands` da solo fallisce a 3, per ogni tempo, perché il valore iniziale è 1 e ogni orbita positiva mantiene valore almeno 1. Queste ostruzioni e il controesempio `5→8` sono formalizzati nei moduli indipendenti sotto `work/integration/audits/`; il testimone obbligatorio `27→31` mostra nel modulo principale che un calo di `P` non implica un calo del valore.

## Certificato finito e casi obbligatori

Il teorema `finite_barrier_contraction_below_16384` usa 127 chunk consecutivi: 125 da 129 testimoni e 2 da 128, per 16.381 input complessivi. Ogni chunk è verificato dal kernel ordinario; non vengono usati `native_decide` o una valutazione monolitica dell'intervallo. `checkChunk_sound`, `ChunkValid.in_range`, `ChunksValid.in_range` e `totalLength_allChunks` dimostrano correttezza e copertura. La minimalità dei tempi è un dato dell'audit esterno, non una premessa del teorema.

| input | `(size,popCount,bitIslands)` | `P` iniziale | primo tempo nell'audit | valore | nuovo `P` |
|---:|---|---:|---:|---:|---:|
| 19 | `(5,3,3)` | 11 | 4 | 11 | 10 |
| 27 | `(5,4,3)` | 12 | 3 | 31 | 11 |
| 850 | `(10,5,8)` | 23 | 1 | 425 | 21 |

I teoremi Lean `test_19`, `test_27`, `test_850` certificano i rispettivi testimoni. I CSV conservano tutti i 75, 75 e 150 tempi positivi candidati, oltre al tempo zero. Il massimo primo tempo nell'audit è 105 a 13449, con `P:29→24`; il massimo valore raggiunto nei 3.194.850 record è 13.557.212 a `(n,k)=(9663,26)`.

La chiusura condizionale usa induzione forte sul valore naturale del potenziale. Un passo accelerato è simulato da un passo standard se `n` è pari e da due passi standard se è dispari; pertanto la convergenza accelerata a 1 implica quella standard. Il certificato finito **non** fornisce la premessa globale `∀n≥3` richiesta da questa implicazione.

## Panoramica dei quattordici livelli

| Livello | Contenuto effettivo | Frontiera |
|---|---|---|
| 1 — Terras Density | Prefissi diadici, prodotto di Eulero, densità | [P]; nessuna convergenza puntuale globale |
| 2 — Sublinear Entropy | Entropia binomiale e contrazione sublineare di Korec | [P]; non implica verità puntuale |
| 3 — Diophantine Rigidity | Equazioni dei cicli, gap logaritmici e rigidità | [P]/[C]/[H] distinti |
| 4 — 2-adic Finitary Bridge | Stati 2-adici coerenti e programmi finitari | Ponti condizionati |
| 5 — Frontier Architecture | Riduzioni costruttive e `Nat.size` | Frontiera esplicita |
| 6 — Diophantine Continued Fractions | Correzione, Legendre, piccoli periodi e riporti | Input aperti non abitati |
| 7 — Penultimate Bridge | Bound sharp e certificati fino al periodo 19 | Carry condizionato |
| 8 — Master/Bit-Run Sieve | Equivalenze canoniche e certificati finiti | Nessuna prova globale |
| 9 — Residue Sieve 256 | 37 sopravvissuti su 256; soglie 130 e 26 | Chiusura solo da [H] |
| 10 — Survivor Tree 16 | 4127 genitori su 65536; soglie 573 e 3 | Chiusura condizionata |
| 11 — Adaptive Sieve | Albero a tre stadi, 559690 classi, run adattivi | Finestra lineare non abitata |
| 12 — Bit Entropy Potential | Hamming, zeroBits, run binari e potenziale | Finestra lineare refutata; drift condizionato |
| 13 — Cycle Exclusion | Equazioni unimodali/multi-picco, `K≤32`, discesa fino a 65535 | `r≤64`; caso generale a 1 picco non chiuso |
| 14 — Carry Barrier Isolation | Taglio, barriera `00`, isole, contrazione finita e chiusura al drift | Drift globale non abitato; nessuna prova di Collatz |

## Verifica e documenti

- Compilazione diretta: PASS, 175.28 secondi; `lake build Collatz`: 8721 job; `lake build`: 8733 job; zero errori/warning.
- Audit installato: **352/352** rapporti `#print axioms`, soltanto assiomi standard; cinque attributi `simp`, zero private e zero apostrofi.
- `VERIFICATION.md`: tabella reale completa degli assiomi, attributi e righe sorgente.
- `proof.md`: argomento matematico e risultato del gate Siege.
- `checks/SHA256SUMS`: manifest deterministico degli artefatti.
- `work/integration/`: componenti congelati, assembler hash-pin, dati e replay standalone.
- `work/independent_checks.py`: audit separato del coordinatore, non certificato Lean.

La fonte bibliografica consultata soltanto come contesto generale è Jeffrey C. Lagarias, [*The 3x+1 Problem: An Overview*](https://arxiv.org/abs/2111.02635). Nessun teorema esterno è usato nella dimostrazione del potenziale o del drift; gli enunciati del modulo sono autocontenuti.
