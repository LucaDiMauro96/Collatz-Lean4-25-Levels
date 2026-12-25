# Audit matematico del brief Collatz — Livello 1

## Esito

Il modulo autonomo `Audit.lean` è compilato con Lean 4.33.1 e Mathlib. Esso **non**
dimostra né confuta la congettura di Collatz e non pretende di completare il modulo
principale richiesto. Fornisce refutazioni verificate di due affermazioni errate e
separa queste dai gap di dimostrazione che non sono controesempi.

## 1. Refutazioni verificate

### La disuguaglianza sulla soglia è vera, non falsa

`Collatz/notes.md:3` afferma che `1/2 < log 2 / log 3` sarebbe falsa, pur riportando
il valore numerico corretto `log 2 / log 3 ≈ 0.63093`. Questa affermazione è
matematicamente errata: da `3 < 4` segue

```
log 3 < log 4 = 2 log 2,
```

e, poiché `log 3 > 0`, si ottiene `1/2 < log 2 / log 3`.
La refutazione è formalizzata da `one_half_lt_log_two_div_log_three`
(`Audit.lean:25-34`). Quindi la disuguaglianza in `problem.txt:66` è corretta e non
va indebolita o invertita. Sono inoltre dimostrati `theta_lt_one` (`:39-41`) e
`theta_lt_two_thirds` (`:43-54`).

### Il ciclo accelerato non ha frequenza dispari `1/3`

Per `acc(1)=2` e `acc(2)=1`, gli indicatori dispari sono `1,0,1,0,...`.
`accelerated_cycle_cesaro_frequency` (`Audit.lean:121-142`) dimostra che la media
Cesàro tende a `1/2`; `not_accelerated_cycle_cesaro_frequency_one_third`
(`:144-151`) dimostra che non può tendere a `1/3`. La prova usa la formula esatta
`oddIndicator (acc^[k] 1) = (1+(-1)^k)/2` (`:98-106`) e la limitatezza delle somme
parziali di `(-1)^k`.

Non c'è qui una contraddizione con `problem.txt:58-59`: quel passo assegna `1/3`
al **ciclo classico** `1 ↦ 4 ↦ 2 ↦ 1`, non al ciclo accelerato. Questo audit non
formalizza il limite classico `1/3`; ne registra soltanto la distinzione matematica.

## 2. Gap che non vanno scambiati per refutazioni

### Stima ingenua di Lyapunov

Per `problem.txt:45-57`, la sola maggiorazione del termine correttivo con `N/3`
non dà un esponente negativo alla soglia critica. `theta_mul_log_three`
(`Audit.lean:56-59`) cancella esattamente il termine principale a `v=theta`, e
`naive_bound_positive_at_threshold` (`:61-65`) dà il maggiorante positivo `N/3`.
Anche a `v=1/2 < theta`, `naive_coefficient_positive_at_one_half` (`:67-78`) dà

```
(1/2) log 3 - log 2 + 1/3 > 0.
```

Dunque la strategia ingenua fallisce anche su un valore di frequenza ammesso
dall'ipotesi e realizzato dal ciclo accelerato. Serve un controllo più preciso del
termine correttivo oppure un'ipotesi supplementare/una soglia più severa.
**Questi risultati non confutano** `lyapunov_descent_of_cesaro_lt_threshold`:
mostrano soltanto che la dimostrazione suggerita non è sufficiente.

### Da Birkhoff quasi ovunque alla densità di Terras

`problem.txt:64-66` combina l'uguaglianza delle misure dei cilindri a ogni `N`
fissato, Birkhoff quasi ovunque e la densità con orizzonte variabile `N`. La prima
è un'identità finita; la seconda dà un limite puntuale fuori da un insieme nullo.
Né l'una né l'altra fornisce da sola una stima uniforme sul numero dei residui
eccezionali quando il cilindro e l'orizzonte crescono insieme. Occorre dimostrare
separatamente il passaggio, ad esempio mediante conteggio/deviazioni dei prefissi
e controllo uniforme del termine correttivo. Il teorema di densità non viene qui
dichiarato falso: viene dichiarato **non dedotto** dagli ingredienti elencati.

Analogamente, un singolo tempo di discesa in `problem.txt:56` non implica da solo
limitatezza. La conclusione in `:57` richiede un argomento ulteriore (ad esempio,
riapplicare l'ipotesi alle code e usare la ripetizione di un valore finito in una
dinamica deterministica). Non viene qui presentato un controesempio all'enunciato
condizionale completo.

## 3. Verifica effettiva

Comando eseguito da `.ultramath/smxx688e6/m6/`:

```
lean Audit.lean 2>&1 | tee audit-build.log
```

Esito finale: **exit code 0**. L'output completo è in `audit-build.log`.
Ogni dichiarazione pubblica sottoposta a `#print axioms` dipende esclusivamente da
`propext`, `Classical.choice`, `Quot.sound`:

| Dichiarazione | Stato | Assiomi stampati |
|---|---|---|
| `one_half_lt_log_two_div_log_three` | [P] | `propext`, `Classical.choice`, `Quot.sound` |
| `theta_lt_one` | [P] | `propext`, `Classical.choice`, `Quot.sound` |
| `theta_lt_two_thirds` | [P] | `propext`, `Classical.choice`, `Quot.sound` |
| `theta_mul_log_three` | [P] | `propext`, `Classical.choice`, `Quot.sound` |
| `naive_bound_positive_at_threshold` | [P] | `propext`, `Classical.choice`, `Quot.sound` |
| `naive_coefficient_positive_at_one_half` | [P] | `propext`, `Classical.choice`, `Quot.sound` |
| `accelerated_cycle_cesaro_frequency` | [P] | `propext`, `Classical.choice`, `Quot.sound` |
| `not_accelerated_cycle_cesaro_frequency_one_third` | [P] | `propext`, `Classical.choice`, `Quot.sound` |

Scansione lessicale eseguita su `Audit.lean`: nessuna occorrenza di `sorry`,
`admit`, `native_decide` o dichiarazioni `axiom`. Non sono stati modificati file
principali del repository.
