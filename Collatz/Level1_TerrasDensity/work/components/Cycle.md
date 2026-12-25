# Direzione E — frequenze dei cicli e limitatezza condizionale

File autonomo: `CycleFrequency.lean` (namespace `CollatzDeltaErgodic`, solo `import Mathlib`).

## Risultati e righe

| Dichiarazione | Riga | Esito |
|---|---:|---|
| `tendsto_prefixAverage_of_periodic` | 67 | [P] Media Cesàro di una successione reale non negativa periodica. |
| `classical_orbit_one_periodic` | 112 | [P] Periodo 3 dell'orbita classica da 1. |
| `accelerated_orbit_one_periodic` | 121 | [P] Periodo 2 dell'orbita accelerata da 1. |
| `trivial_cycle_cesaro_frequency` | 131 | [P] Frequenza `1/3` sul ciclo classico `1 ↦ 4 ↦ 2 ↦ 1`. |
| `accelerated_trivial_cycle_cesaro_frequency` | 152 | [P] Frequenza corretta `1/2` sul ciclo accelerato `1 ↦ 2 ↦ 1`. |
| `not_accelerated_trivial_cycle_frequency_one_third` | 177 | [P] Il valore `1/3` è escluso per il ciclo accelerato. |
| `one_third_lt_log_two_div_log_three` | 185 | [P] La frequenza classica è sotto la soglia logaritmica. |
| `bounded_natSequence_of_periodic` | 202 | [P] Ogni successione naturale periodica è limitata. |
| `boundedOrbit_of_descent` | 213 | [P] Induzione ben fondata: positività + orbita di 1 limitata + discesa ⇒ orbite limitate. |
| `collatz_bounded_of_descent` | 263 | [P, condizionale] Istanziazione a Collatz accelerato; **[H]** è l'ipotesi `hdesc`, non dimostrata. |

Il teorema sul ciclo classico riguarda l'orbita che inizia in 1; non afferma che ogni intero raggiunga 1. Il teorema di limitatezza non deduce `hdesc` dalla soglia di Cesàro e non dimostra la congettura di Collatz. Il termine correttivo di Lyapunov, Birkhoff e il teorema di densità non sono trattati in questo modulo.

Nota di audit: contrariamente a un'avvertenza nel testo condiviso, numericamente `1/2 < log 2/log 3 ≃ 0.63093` è vera. Questo non colma il gap di discesa: la stima uniforme ingenua del termine correttivo resta il problema. La dimostrazione formale della disuguaglianza con `1/2` è nella direzione D; qui si dimostra soltanto quella con `1/3`, necessaria al ciclo classico.

## Verifica effettivamente eseguita

Dalla directory `.ultramath/smxx688e6/m5/`:

```bash
lean CycleFrequency.lean 2>&1 | tee check-output.txt
```

Esito: codice di uscita 0 con Lean 4.33.1. `check-output.txt` contiene tutti i `#print axioms`: ogni dichiarazione elencata dipende al massimo da `propext`, `Classical.choice`, `Quot.sound` (i due lemmi di periodicità non richiedono `Classical.choice`).

Controllo lessicale eseguito:

```bash
rg -n '\b(sorry|admit|native_decide|axiom)\b' CycleFrequency.lean
```

Esito: nessuna occorrenza. Non sono stati modificati file del repository principale.
