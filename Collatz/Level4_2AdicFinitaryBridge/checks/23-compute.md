# Ricomputazione finita del claim #23

Tipo: `compute`. Il programma indipendente è `work/finite_tests.py`; non importa né esegue codice Lean e usa
solo la libreria standard Python. Gli anchor manuali verificano prima le parole `(true)`, `(true,false)`,
`(false,true)`, `(true,true)` e il razionale `1/5`.

Comando:

```bash
python3 Collatz/Level4_2AdicFinitaryBridge/work/finite_tests.py
```

Esito: `0`; log completo `checks/finite-tests.log`; dati strutturati `checks/finite-tests-summary.json`.

Copertura, tutta `PASS`:

- tutte le 127 parole di lunghezza al più `6`;
- 5.461 confronti candidato/prefisso, con esattamente un rappresentante per parola;
- 769 proiezioni di Eulero, 1.134 equazioni periodiche di livello e 5.670 proiezioni periodiche fino al livello
  `8`;
- 455 identità di orbita naturale e 845 confronti sulle cifre binarie;
- 24 parole con punto fisso affine intero e 6 con ciclo naturale positivo nell'intervallo esaustivo scelto;
- tutti i 65 casi `S = 0` e tutti i 2.080 casi `S = 1` con periodo al più `64`;
- in questo intervallo i soli testimoni positivi per `S = 1` sono `(1,2,0)` e `(2,2,1)`, e il solo dispari è
  `n = 1`;
- 127 controlli nel caso degenere `ZMod 1`.

Per `S = 1`, il programma controlla anche la ragione aritmetica dei casi `k ≥ 3`: `C = 2^i`, mentre
`Λ = 2^k-3` è dispari e almeno `5`, quindi non divide `C`. Questa ricomputazione è limitata agli intervalli
indicati e non viene presentata come una nuova prova globale.

Il test anchor su zero verifica `orbit(0,1) = 0` e `0 ∉ {1,2}` (`zero_period_checks: 1`), quindi il dominio
positivo della nuova ipotesi.

Sono stati inoltre elaborati i test kernel mirati `checks/EdgeCases.lean`, con 12 report assiomatici standard e
log `checks/edge-cases.log`. In particolare `all_finitary_cycle_exclusion_false` confuta la precedente versione
dell'ipotesi su tutti i finitari.
