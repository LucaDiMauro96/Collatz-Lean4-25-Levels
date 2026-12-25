# Level 13 — Cycle Exclusion

Sviluppo autonomo Lean 4.33.1/Mathlib per equazioni diofantee dei cicli e discesa numerica. I Livelli 1–12 non sono modificati; l'unico cambiamento Lake è la nuova radice `Collatz.Level13_CycleExclusion.CollatzCycleExclusion`.

## Stato: risultati forti, ma obiettivo generale non chiuso

Il modulo **non** dimostra l'esclusione a 1 picco per ogni `r`. Dimostra incondizionatamente l'esclusione per `r ≤ 64`, mantenendo esplicita la frontiera di Steiner per `r > 64`. Non viene abitata la convergenza globale di Collatz.

I teoremi principali sono:

- `one_peak_cycle_diophantine`: ritorno a 1 picco se e solo se
  $(2^(r+e)-3^r)m = 2^e-1$, con `3^r < 2^(r+e)`;
- `no_nontrivial_one_peak_cycle_of_r_le_64`: esclusione incondizionata per `r ≤ 64`;
- `cycle_start_eq_correction_div_gap`: identità esatta `n = C/(2^K-3^S)` su un ciclo, con `C > 0` e `3^S < 2^K`;
- `acceleratedOrbit_ne_of_le_32`: nessun ritorno non banale per `1 ≤ K ≤ 32`;
- `accelerated_descent_below_65536`: per ogni `3 ≤ n < 65536`, esiste `1 ≤ k ≤ 15 * Nat.size n` con `acceleratedOrbit n k < n`.

## Perché `r ≤ 64` non basta per Steiner

Dall'equazione `(2^(r+e)-3^r)m = 2^e-1` segue la finestra

$$2^(r+e-1) < 3^r < 2^(r+e),$$

che determina un solo `e = Nat.size(3^r)-r`. Il gap `2^e ≤ 2^(r+e)-3^r` e la non-divisibilità sono certificati per `2 ≤ r ≤ 64`, escludendo ogni soluzione non banale in quell'intervallo. Il lemma `onePeak_parameters_trivial_of_forall_gap` mostra solo quale ipotesi chiuderebbe il caso generale; non è una prova per ogni `r`.

## Bound per `K ≤ 32`

La stima sharp `C + 2^K ≤ 3^S 2^(K-S)` implica, su ogni ciclo,

$$n \le \frac{3^S2^(K-S)-2^K}{2^K-3^S}.$$

Il massimo è `132105309184/5077565 = 26017.453...`, a `(K,S) = (27,17)`. Il modulo usa il bound più largo `n < 32768` e 128 chunk da 256 input per escludere ogni ritorno con `1 ≤ K ≤ 32` per `n ≥ 3`, inclusi periodi non minimali e punti fissi (zero è l'unico punto fisso).

## Discesa reale fino a 65535

Tutti i 65.533 input hanno un testimone entro `15 * Nat.size n`, certificato da 256 chunk bilanciati e da una ricerca lineare con prova induttiva di correttezza/minimalità.

- A 27: primo testimone `k = 59`, valore 23; `k = 70` è un altro testimone con valore 1.
- Massimo rapporto `k/size`: `59/5 = 11.8`, unico a 27.
- Massimo tempo: 135, unico a 35655.
- La minima costante intera numerica è 12; 11 fallisce solo a 27 e 31. Il teorema Lean conserva la costante richiesta 15.

## Panoramica dei tredici livelli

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
| 13 — Cycle Exclusion | Equazioni unimodali/multi-picco, `K ≤ 32`, discesa fino a 65535 | `r ≤ 64`; caso generale a 1 picco non chiuso |

## Per il possibile Livello 14

Non basta enunciare `S ≤ 68` o `t ≤ 5`: `S` non conta i minimi locali `t`, `3^S < 2^K` non limita `K`, e la condizione Legendre `2K(2^K-3^S) ≤ 3^S log 3` richiede una prova indipendente. Il ritorno banale `(1,8,4,175)` la fallisce. Inoltre una famiglia affine astratta può soddisfare equazione e sharp bound senza essere una parola di parità realizzabile.

La discesa fornisce invece un risultato diretto: un ciclo non banale ha minimo almeno 65536. Ogni esclusione futura dovrà unire decomposizione in blocchi, bound effettivi, integrali e divisibilità, e realizzazione effettiva delle parole di parità.

## Verifica e documenti

- `lake env lean Collatz/Level13_CycleExclusion/CollatzCycleExclusion.lean`: zero errori/warning.
- `lake build Collatz`: 8720 job; `lake build`: 8732 job.
- **571/571** rapporti `#print axioms`, solo `propext`, `Classical.choice`, `Quot.sound`.
- 17 attributi `simp`, zero apostrofi, zero dichiarazioni private.
- Quattro test fail-closed e ricalcoli indipendenti completi.
- `VERIFICATION.md`: tabella reale completa e limiti espliciti.
- `proof.md`: dimostrazioni e frontiera aperta; `checks/SHA256SUMS`: manifest dei file verificati.

Lo status originale resta **NOT YET** per il solo teorema generale a 1 picco; non viene presentato come un gate `PROVED`.
