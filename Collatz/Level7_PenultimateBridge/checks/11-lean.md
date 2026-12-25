# Controllo Lean — Livello 7

## Modulo e sorgente

Lean `4.33.1`, Mathlib del progetto. Modulo `CollatzPenultimateBridge.lean`, 2.322 righe. SHA-256:

```text
5ca410dae9d1253e61324f89b9cd1c617484ee0ff1aeedae05c90c49f9811264
```

`work/audit_source.py`, dopo lo stripping dei commenti annidati, conferma solo `import Mathlib`, `warningAsError`, zero
`sorry`, `admit`, `native_decide`, `opaque` e dichiarazioni `axiom`.

## Build

| Comando | Exit | Misura | Log |
|---|---:|---:|---|
| `lake env lean -DwarningAsError=true Collatz/Level7_PenultimateBridge/CollatzPenultimateBridge.lean` | 0 | log vuoto | `checks/module-direct.log` |
| `lake build Collatz` | 0 | 8.713 job | `checks/lake-collatz.log` |
| `lake build` | 0 | 8.725 job | `checks/lake-all.log` |

Nessun `warning:` o `error:` nei log. I Livelli 1–6 non sono stati modificati.

## Axiomi

```bash
python3 Collatz/Level7_PenultimateBridge/work/generate_axioms.py
lake env lean Collatz/Level7_PenultimateBridge/checks/Axioms.lean
python3 Collatz/Level7_PenultimateBridge/work/check_axioms.py
```

Risultato:

```text
PASS: 245/245 named public declaration reports
PASS: only standard axioms: Classical.choice, Quot.sound, propext
PASS: 0 private declarations also checked by the module build
```

Le 245 voci sono 182 `theorem`, 58 `def`, 3 `structure`, 1 `abbrev`, 1 `instance`. `smallPeriod19_fin_certificate` non
dipende da alcun assioma. La tabella completa è in `VERIFICATION.md`; log e manifest sono in `checks/`.

## Confronto degli enunciati

Sono stati controllati i tipi di `cycleLogForm_le_sharp_upper`, `smallPeriod19_fin_certificate`,
`carry_blockBitBound`, `carry_size_orbit_balance`, `finitePositiveCycleExclusion_19`,
`carryOverflowNonPersistence_iff_level8`, `level7_penultimate_implies_level8`,
`penultimateCollatzBridge_iff`, `legacyObligations_of_penultimate`, `effectiveTail_of_exponential`,
`effectiveTail_of_oddCount` e `no_gap_of_sameWitnessComparison`.

Il teorema centrale ha esattamente i due campi richiesti e la conclusione positiva Level 8. La prova usa Carry; il
modulo non contiene una prova `EffectiveBakerLogLinearBound → OnlyTrivialPositiveCycles`. L'entry #3 del ledger resta
aperta e non è una dipendenza del risultato finale.

**PASS: elaborazione, build, tipi e chiusura assiomatica.**
