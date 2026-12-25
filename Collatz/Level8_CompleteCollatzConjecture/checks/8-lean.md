# Controllo Lean — Livello 8

## Modulo e sorgente

Lean `4.33.1`, Mathlib del progetto. `CollatzMasterArchitecture.lean`, 17.139 righe. SHA-256:

```text
c69ab5fce3b5914740baa9fada1511dbdacb596df6e6400e7520bb111d8a0b30
```

`work/audit_source.py`, dopo lo stripping dei commenti annidati, conferma solo `import Mathlib`, `warningAsError`, zero
`sorry`, `admit`, `native_decide`, `opaque` e dichiarazioni `axiom`.

## Build

| Comando | Exit | Misura | Log |
|---|---:|---:|---|
| `lake env lean -DwarningAsError=true Collatz/Level8_CompleteCollatzConjecture/CollatzMasterArchitecture.lean` | 0 | log vuoto | `checks/module-direct.log` |
| `lake build Collatz` | 0 | 8.715 job | `checks/lake-collatz.log` |
| `lake build` | 0 | 8.727 job | `checks/lake-all.log` |

Nessun `warning:`, `error:` o `sorryAx` nei log. Livelli 1–7 non modificati. La pulizia tecnica di
`work/bit_sieve/components/FiniteCertificates.lean` è stata verificata separatamente con
`lake env lean -DwarningAsError=true`: exit `0`, nessun warning e solo assiomi standard nei due report finali.

## Axiomi

```bash
python3 Collatz/Level8_CompleteCollatzConjecture/work/generate_axioms.py
lake env lean Collatz/Level8_CompleteCollatzConjecture/checks/Axioms.lean
python3 Collatz/Level8_CompleteCollatzConjecture/work/check_axioms.py
```

Risultato:

```text
PASS: 1879/1879 named public declaration reports
PASS: only standard axioms: Classical.choice, Quot.sound, propext
PASS: 10 private declarations also checked by the module build
```

Le 1.879 voci comprendono 1.146 `theorem`, 431 `def`, 225 `lemma`, 52 `abbrev`, 22 `structure`, 2 `instance` e 1
`inductive`. La tabella completa è in `VERIFICATION.md`.

Un primo run aveva segnalato 1.837/1.838 perché il parser fermava `acceleratedOrbit_succ'` al primo apostrofo. Il
regex è stato corretto per leggere fino al delimitatore prima di `depends on`/`does not depend`, e il controllo è
stato rieseguito con copertura completa.

## Confronto degli enunciati

Sono stati controllati i tipi di `acceleratedCollatz_iff_standardCollatz`, `collatz_master_equivalences`,
`collatz_of_diophantine_and_descent_frontier`, `accelerated_of_legacy_rigidity_and_lyapunov`,
`deltaZFC_collatz_hierarchy` e `smallPeriod19_fin_certificate`.

`LyapunovFrontier` contiene esattamente `DiophantineFinitePrefixRigidity ∧ LyapunovDescentHypothesis`, con la premessa
di frequenza. La vecchia interfaccia diretta è ritratta. `cycles` usa `ResidualLargeCycleData` con `S≠1`; i casi finiti
sono prove, non campi aperti. Il record è un `Type` con proof term e nessun abitante della frontiera.

**PASS: elaborazione, build, tipi e chiusura assiomatica.**
