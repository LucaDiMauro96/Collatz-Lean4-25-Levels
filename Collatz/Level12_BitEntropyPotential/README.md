# Level 12 — Bit Entropy Potential

Sviluppo autonomo Lean 4.33.1/Mathlib per peso di Hamming, bit zero, run binari e potenziale discreto. **Non dimostra Collatz in modo incondizionato.** I Livelli 1–11 non sono modificati; l'unico cambiamento Lake è la nuova radice `Collatz.Level12_BitEntropyPotential.CollatzBitPotential`.

## Correzione decisiva

Il certificato richiesto `k ≤ 12 * Nat.size n` per ogni `3 ≤ n < 16384` è **falso**. A `n = 27`, `Nat.size 27 = 5`, ma per ogni `k` vale `k ≤ 2 * cycleOdds 27 k`. Quindi non esiste alcun testimone stretto `2 * cycleOdds n k < k`.

L'orbita arriva a 1 al tempo 70 con 41 stati dispari; dopo, il ciclo `1 ↔ 2` mantiene margini 12/13. Il modulo dimostra `no_goodTime_27`, `bitWindow_12_16384_false` e `not_linearBitWindowCollatzConjecture` con il solo kernel ordinario, senza `native_decide`.

Sei piccoli chunk certificano invece la parte valida per `3 ≤ n < 27`. Il profilo Python completo conta 14.753 successi e 1.628 assenze su 16.381 input; il massimo rapporto finito è `65/14`. È un audit numerico separato, non una certificazione Lean delle singole righe.

## Convenzioni

- **[P]**: teorema incondizionato in ZFC.
- **[C]**: conseguenza con premessa esplicita.
- **[H]**: proposizione aperta non abitata, qui `BitPotentialDriftHypothesis`.
- **[X]**: controesempio o formulazione refutata.

## Panoramica dei dodici livelli

| Livello | Contenuto effettivo | Frontiera |
|---|---|---|
| 1 — Terras Density | Prefissi diadici, prodotto di Eulero, densità | [P]; nessuna convergenza puntuale globale |
| 2 — Sublinear Entropy | Entropia binomiale e contrazione sublineare di Korec | [P]; non implica verità puntuale |
| 3 — Diophantine Rigidity | Formule dei cicli, gap logaritmici e rigidità | [P]/[C]/[H] distinti |
| 4 — 2-adic Finitary Bridge | Stati 2-adici coerenti e programmi finitari | Ponti condizionati |
| 5 — Frontier Architecture | Riduzioni costruttive e dinamica di `Nat.size` | Frontiera esplicita |
| 6 — Diophantine Continued Fractions | Correzione affine, frazioni continue, piccoli periodi, riporti | Input aperti non abitati |
| 7 — Penultimate Bridge | Bound sharp e certificati fino al periodo 19 | Carry condizionato |
| 8 — Master/Bit-Run Sieve | Equivalenze canoniche e certificati finiti | Nessuna prova globale |
| 9 — Residue Sieve 256 | 37 sopravvissuti su 256; soglie 130 e 26 | Chiusura solo da [H] |
| 10 — Survivor Tree 16 | 4127 genitori su 65536; soglie 573 e 3 | Chiusura condizionata |
| 11 — Adaptive Sieve | Albero a tre stadi, conteggio 559690, run adattivi | Finestra lineare confutata |
| 12 — Bit Entropy Potential | Hamming, zeroBits, run binari, potenziale e drift | Finestra lineare refutata; drift solo condizionato |

La catena formalizza riduzioni e certificati; non trasforma le ipotesi residue in una dimostrazione cumulativa di Collatz.

## `Nat.popCount` e `zeroBits`

La toolchain installata non ha `Nat.popCount`; il modulo lo definisce come `n.bits.count true`. I teoremi `[P]` principali sono:

- invarianza del peso nei passi pari;
- `Nat.popCount n ≤ Nat.size n`;
- decremento esatto di `zeroBits` di uno per `2 ≤ n` pari;
- run pari iniziale uguale a `padicValNat 2 n` per `n > 0`;
- `padicValNat 2 n ≤ zeroBits n < Nat.size n`;
- bilancio positivo `zeroBits(out)+popCount(out)+k ≤ zeroBits n+popCount n+2*S_k`, esattamente equivalente a `size_orbit_add_k_le` tramite il nuovo teorema `zeroBits_orbit_block_le_iff_size_orbit_add_k_le`; non è una stima indipendente sui bit nulli.

A zero sono presenti controesempi espliciti: le ipotesi di positività non vengono rimosse.

## Run di bit 1 e potenziale

Per `Odd m`, `1 ≤ r`, `n+1 = 2^r m`, il modulo dimostra tutti gli stati dispari prima di `r`, l'endpoint pari `3^r*m-1`, e

$$Nat.popCount(n)=Nat.popCount(m-1)+r.$$

Dimostra anche `size n = size(m-1)+r`, `zeroBits n = zeroBits(m-1)` e `bitPotential α β n = bitPotential α β (m-1)+(α+β)r`.

Le righe `r = 1,2,3,4` certificano endpoint e valori di Hamming concreti `(85→128)`, `(683→1538)`, `(759→2564)`, `(9711→49166)`. Il peso globale può aumentare o diminuire per i riporti: non esiste una variazione uniforme `zeroBits` endpoint–input con costante `d`.

## Drift e chiusure condizionate

Il lemma vacuo `bitPotentialDriftHypothesis_of_linearBitWindow` è stato eliminato: dalla finestra falsa non viene più esportata alcuna implicazione. `BitPotentialDriftHypothesis` resta invece una frontiera condizionale **aperta**, non abitata nel modulo, e implica con prova non vacua:

- `AcceleratedCollatzConjecture`, per induzione ben fondata sul potenziale;
- `StandardCollatzConjecture`, per simulazione ordinaria a passi 1/2;
- `CarryOverflowNonPersistence`, per arrivo a 1 dopo la convergenza, non dal testimone originario di drift.

Il drift non viene abitato. A `850` si vede che sparsità e calo di size non bastano a far calare il potenziale; a `19` e `35` il potenziale cala senza calo di size o valore allo stesso tempo.

## Verifica

- `lake env lean Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean`: zero errori/warning.
- `lake build Collatz` e `lake build` completo: zero errori e zero warning.
- **187/187** rapporti pubblici `#print axioms`, solo `propext`, `Classical.choice`, `Quot.sound`.
- 19 attributi `simp`, zero apostrofi, 5 helper privati coperti dalla build.
- Quattro test fail-closed e ricalcolo indipendente completo.
- Gate Siege **PROVED #33**, con `lean`, `model` e anche `compute`; tabella completa in `VERIFICATION.md`; argomento in `proof.md`; checksum riproducibili in `checks/SHA256SUMS`.

## Riproduzione dalla radice del progetto

```bash
lake env lean -o Collatz/Level12_BitEntropyPotential/CollatzBitPotential.olean \
  Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean
lake build Collatz
lake build
python3 Collatz/Level12_BitEntropyPotential/work/independent_checks.py
python3 Collatz/Level12_BitEntropyPotential/work/audit_release.py \
  Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean \
  --module Collatz.Level12_BitEntropyPotential.CollatzBitPotential \
  --out Collatz/Level12_BitEntropyPotential/checks/release
lake env lean Collatz/Level12_BitEntropyPotential/checks/release/Axioms.lean \
  > Collatz/Level12_BitEntropyPotential/checks/release/axioms.log 2>&1
python3 Collatz/Level12_BitEntropyPotential/work/audit_release.py \
  Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean \
  --module Collatz.Level12_BitEntropyPotential.CollatzBitPotential \
  --out Collatz/Level12_BitEntropyPotential/checks/release \
  --check-log Collatz/Level12_BitEntropyPotential/checks/release/axioms.log
(cd Collatz/Level12_BitEntropyPotential && sha256sum -c checks/SHA256SUMS)
```
