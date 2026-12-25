# CHECK #22 — ricalcoli del sottogoal tecnico

PASS come audit numerico dei tre componenti, non come sostituto del Lean.

- 4608 tagli e 1280 casi doppio zero per la barriera;
- tutti gli `n<16384` per la semantica XOR/run;
- 3194850 tempi candidati, 127 chunk Lean e 303 righe complete per la contrazione;
- secondo replay G: 64 digest di chunk, 300 righe positive e 16381 righe del candidato concordanti.

Log: `checks/independent-checks.log`, `checks/finite-certificate-independent.log`, `checks/independent-api-release.log`.
