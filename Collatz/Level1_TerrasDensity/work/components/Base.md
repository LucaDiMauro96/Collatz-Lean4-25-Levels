# Collatz: modulo base autonomo (direzione F)

`CollatzDeltaErgodic.lean` importa soltanto `Mathlib` e usa il namespace
`CollatzDeltaErgodic`. Non modifica alcun file del repository principale e non
afferma la congettura di Collatz.

## Contenuto riutilizzabile

- `collatzStep`, `acceleratedStep`, `oddBit`, `acceleratedOrbit`, `parityVector`, `shift`;
- equazioni pari/dispari dei due passi, positività e `acceleratedStep_le_two_mul`;
- `shift_parityVector`, additività dei tempi e positività di ogni iterata positiva;
- `oddCount`, `cesaroMean` e i bound `0 ≤ cesaroMean ≤ 1`;
- `thetaCrit`, `thetaCrit_mem_Ioo`, `three_rpow_thetaCrit` e `half_lt_thetaCrit`;
- i cicli `1 ↦ 4 ↦ 2 ↦ 1` (classico) e `1 ↦ 2 ↦ 1` (accelerato);
- `ReachesOne`, `OrbitBounded` e `orbitBounded_of_reachesOne`, senza esclusione
  non dimostrata di cicli non banali.

## Correzione importante

L'affermazione secondo cui `1/2 < log 2 / log 3` sarebbe falsa è essa stessa
errata. Il teorema `half_lt_thetaCrit` la dimostra in Lean: poiché `3 < 4`,
si ha `log 3 < log 4 = 2 log 2`, e `log 3 > 0`. Restano invece aperti nel brief
i problemi sul termine correttivo della discesa e sul passaggio da Birkhoff alla
densità di Terras; questo modulo non li nasconde né dichiara di risolverli.

## Verifica effettivamente eseguita

```bash
cd .ultramath/smxx688e6/m4
lean CollatzDeltaErgodic.lean 2>&1 | tee build.log
./verify.py > verification.log 2>&1
```

Ambiente: Lean 4.33.1, con il `LEAN_PATH` fornito. Entrambi i comandi sono
terminati con codice 0. Lo script ricompila il file, richiede un `#print axioms`
per ognuno dei 47 teoremi pubblici e ammette soltanto `propext`,
`Classical.choice`, `Quot.sound`. L'output completo è in `build.log`; il riepilogo
finale di `verification.log` è:

```text
VERIFIED: Lean exit 0; 47/47 public theorems have an axiom report; all dependencies are standard; no prohibited source token.
```

La tabella dichiarazione per dichiarazione è in `VERIFICATION.md`.

## Limiti deliberati

Questo è il nucleo infrastrutturale, non l'intero programma del brief: la
biiezione dei prefissi, le identità logaritmiche finite, la misura di Bernoulli,
Birkhoff, la densità di Terras e l'interfaccia diofantea sono demandate ai moduli
specialistici. Nessun enunciato più debole viene presentato come sostituto di
quei risultati.
