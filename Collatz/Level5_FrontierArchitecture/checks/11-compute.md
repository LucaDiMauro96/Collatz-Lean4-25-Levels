# Ricomputazione del claim #11

Tipo: `compute`. Programma indipendente: `work/finite_tests.py`, solo libreria standard Python.

Comando:

```bash
python3 Collatz/Level5_FrontierArchitecture/work/finite_tests.py
```

Esito `0`, tutti `PASS`; log `checks/finite-tests.log`, dati `checks/finite-tests-summary.json`.

Copertura:

- 256 passi con input `0 ≤ n < 256`: formula pari, alternative dispari e condizioni esatte di overflow;
- 2.560 coppie `(x,L)` con `x < 256`, `L < 10`: equivalenza fra bound di potenza, `Nat.size` e finestra `testBit`;
- 2.560 controlli di stabilizzazione dei residui `x % 2^k` fino a `k = 10`, compreso il livello usato dalla prova;
- 16 orbite iniziali con collisione esplicita `i+p ≤ 2^L` e verifica del periodo;
- 9 finestre successor che falliscono, confermando la necessità di un bound finito;
- anchor manuali per `0,1,3,5,9` e supporto vuoto di zero.

Il test è finito e non viene presentato come prova di Collatz né come prova globale di un rango.
