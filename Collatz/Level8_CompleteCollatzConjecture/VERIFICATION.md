# Verifica del Livello 8

## Esito meccanico e confine matematico

**Modulo maestro compilato, build complete, audit assiomatico e ricomputazioni superate.** Le equivalenze e il record
sono dimostrati in ZFC; la chiusura finale resta condizionata a Baker + Sharp Comparison, rigidità e Lyapunov.
**Non è una prova incondizionata di Collatz.** Rigidità + Lyapunov bastano da sole per la conclusione accelerata, e
questa ridondanza è esplicita.

Toolchain: Lean `4.33.1`, Mathlib del progetto. Solo `import Mathlib`, `warningAsError` attivo. Dopo la patch ai Livelli 4–7, il master è stato rigenerato con `work/assemble.py`; Livelli 1–3 e `CollatzBitRunSieve.lean` restano invariati. La pulizia tecnica successiva ha modificato soltanto le due prove nel componente legacy `work/bit_sieve/components/FiniteCertificates.lean` e i metadati di verifica, senza cambiare le firme dei teoremi.

SHA-256 del modulo verificato:

```text
c69ab5fce3b5914740baa9fada1511dbdacb596df6e6400e7520bb111d8a0b30  CollatzMasterArchitecture.lean
```

Gli hash finali sono in `checks/SHA256SUMS`.

## 1. Compilazione e audit del sorgente

| Comando | Exit | Misura | Log |
|---|---:|---:|---|
| `lake env lean -DwarningAsError=true Collatz/Level8_CompleteCollatzConjecture/CollatzMasterArchitecture.lean` | `0` | log vuoto | `checks/module-direct.log` |
| `lake build Collatz` | `0` | **8.715 job** | `checks/lake-collatz.log` |
| `lake build` | `0` | **8.727 job** | `checks/lake-all.log` |
| `python3 Collatz/Level8_CompleteCollatzConjecture/work/audit_source.py` | `0` | 3 `PASS` | `checks/source-audit.log` |

Nei log non compaiono `warning:`, `error:` o `sorryAx`. L'audit elimina i commenti annidati e conferma zero `sorry`,
`admit`, `native_decide`, `opaque` e dichiarazioni `axiom`. Il componente legacy
`work/bit_sieve/components/FiniteCertificates.lean`, non incluso nei target Lake, è stato elaborato separatamente con
`-DwarningAsError=true`: zero warning/errori e soli assiomi standard per `size_descent_88_finite` e `reachesOne_finite`.

Il modulo include i proof term autonomi dei Livelli 1, 2, 4, 5, 6 e 7, più il core del Livello 3 presente nel Livello
6. Non concatena il sorgente completo del Livello 3, evitando duplicati. Le nuove equivalenze e il record sono nello
stesso modulo, con adapter dimostrati per passo/orbita.

## 2. Copertura delle dichiarazioni e assiomi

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
`inductive`. Non compare `sorryAx` o assiomi custom. Il parser include `@[simp]` e nomi con apostrofo: il caso
`acceleratedOrbit_succ'` aveva causato un iniziale 1.837/1.838, corretto e rieseguito.

Output grezzo: `checks/axioms.log`; manifest: `checks/declarations.json`; riepilogo: `checks/axioms-summary.json`.
La tabella completa è nella sezione 8.

## 3. Test indipendenti

```bash
python3 Collatz/Level8_CompleteCollatzConjecture/work/independent_checks.py
```

Exit `0`; log `checks/independent-checks.log`. Definizioni reimplementate in Python, senza leggere il codice Lean.

| Copertura | Controlli |
|---|---:|
| Clock standard/accelerato | 25.600 stati |
| Stati accelerati a `1` | 8.995, più confronto `1≤n≤1000` |
| Leggi di coerenza diagonale | 5.824 |
| Orbite per il cassetto | 65 |
| Casi non banali `3≤n≤572`, `1≤k≤19` | 10.830 |
| Totale assertion, inclusi sharp/descent/anchor | **59.687** |

I 18 ritorni nel rettangolo positivo sono solo a `1,2` e tempi pari; `S=1` produce esattamente `(1,2)` e `(2,2)`. Il
clock è verificato per costo 1/2 secondo parità. Il cassetto produce collisioni ordinate con `i+p≤2^L`. Zero è un
controesempio alla conclusione `1`.

Il primo titolo della coerenza riportava 32.768 per errore tipografico; è stato corretto in 5.824 e il programma è
stato rieseguito. Il totale delle assertion era già calcolato sul numero corretto di test.

## 4. Revisione Ultramath

Lo swarm iniziale `smxxtzvq7`, otto membri `moonshotai/kimi-k3.1-pro`, è terminato **solved** con sei soluzioni
accettate e due direzioni abbandonate senza soluzione:

- clock standard/accelerato e cross-check Level 1;
- tutte le sei equivalenze a coppie e `BoxPointwise`;
- aritmetica finita e classificazione `S=1`;
- `Coherent2AdicInt`, natural-image/stabilization e cassetto;
- `BoxPointwise` e audit di vacuità del record;
- chiusura condizionata con rigidità/Lyapunov legacy e confronto residuo.

I report sono stati letti e ricompilati personalmente con `-DwarningAsError=true`; gli scratch cross-check sono stati
rieseguiti con `LEAN_PATH` corretto dopo aver generato gli `.olean` locali in `.scratch`.

L'audit avversariale parziale ha individuato due punti poi corretti: la prima interfaccia Lyapunov eliminava la
premessa di frequenza, e il confronto large-cycle non distingueva `S=1`. La voce #4 del ledger è **retratta** e
sostituita dalla chiusura esatta. `smxxv8nyy`, otto membri, verifica il file corretto e il suo hash; il resoconto è
in `checks/8-model.md`.

## 5. Controlli Siege

Il gate storico restituiva, prima dell'ultimo allineamento tecnico:

```text
PROVED #8. The argument was checked by: lean, model.
  self: PASS: lettura della copia pulita, clock, algebra, quantificatori, legacy, record e confini aperti; nessun gap trovato
  compute: PASS: 59687 assertion indipendenti su clock, coerenza, cassetto, periodi finiti, sharp e discesa
  lean: PASS: build diretta zero warning, Collatz 8714 job, completa 8726 job, 1878/1878 report standard e tipi confrontati
  model: PASS: otto audit finali accettati dopo riesecuzione; 1878 report pubblici, 3663 costanti e regressione TYPEHASH byte-identica
```

Dopo la pulizia tecnica, il sorgente corrente è `CollatzMasterArchitecture.lean` a 17.139 righe, SHA-256
`c69ab5fce3b5914740baa9fada1511dbdacb596df6e6400e7520bb111d8a0b30`. I report freschi sono 1.879/1.879 con soli
assiomi standard; anche `work/bit_sieve/components/FiniteCertificates.lean` elabora con `warningAsError` e i due
teoremi finali non dipendono più da `sorryAx`.

Sono registrati:

- `checks/8-proof.md`: copia pulita dell'enunciato e dell'argomento;
- `checks/8-read.md`: lettura `self`, non indipendente;
- `checks/8-compute.md`: ricomputazione finita;
- `checks/8-lean.md`: build, tipi e assiomi;
- `checks/8-model.md`: otto revisioni finali da altri modelli.

Nessun controllo richiesto dal profilo adottato è stato saltato. Output: `checks/siege-gate.log`; inserimenti
append-only: `checks/ledger-commands.log`. Il gate certifica il modulo e le chiusure condizionate, non la congettura.

Comando:

```bash
python3 .skill/siege-workflow/scripts/ledger.py gate Collatz/Level8_CompleteCollatzConjecture
```

## 6. Limiti e controlli non rivendicati

- `EffectiveBakerLogLinearTail`, `SharpCorrectionComparison`, `DiophantineFinitePrefixRigidity` e
  `LyapunovDescentHypothesis` restano **[H]**, non abitati.
- Il confronto è su `ResidualLargeCycleData = NontrivialLargeCycleData ∧ S≠1`; `k≤19` e `S=1` sono prove distinte,
  non casi inclusi nel campo aperto.
- Rigidità + Lyapunov bastano da sole per Level 8. Baker/Sharp sono ridondanti nella chiusura combinata ma utilizzati
  nel prodotto autonomo di esclusione dei cicli.
- La prima interfaccia con discesa diretta è stata ritratta: era più forte della definizione legacy con frequenza.
- `CarryOverflowNonPersistence ↔ Level8`: Carry non è una riduzione parziale indipendente.
- Il certificato finito non copre `k>19`; `S=1` non implica il caso generale o `n=1` senza l'ipotesi dispari.
- I dati affini non sono cicli effettivi; `AffineCycleData` e orbita restano separati.
- Terras e Korec sono risultati di densità, non teoremi puntuali. Il cassetto da solo non dà convergenza o cicli banali.
- Il record è un `Type` con proof term e un testimone `Coherent2AdicInt`; non certifica etichette proposition-only e
  non contiene un abitante della frontiera.
- Zero non raggiunge `1`; `n=1` usa tempo zero.

## 7. Riproducibilità e idempotenza

Il controllo `checks/idempotence.log`, exit `0`, confronta byte per byte prima e dopo una seconda esecuzione:

```text
PASS: assembler is byte-idempotent
PASS: axiom generator and manifest are byte-idempotent
PASS: complete axiom-table updater is byte-idempotent
```

I manifest esistenti dei Livelli 4, 5, 6 e 7 passano rispettivamente per 11, 23, 49 e 51 file
(`checks/previous-levels.log`). I Livelli 1–3 sono inclusi nelle build complete senza warning/errori; nessun sorgente
dei Livelli 1–7 è stato modificato. Come osservato dall'audit di provenance, per i Livelli 1–3 non esistono manifest
SHA-256 storici indipendenti: la loro assenza di modifiche è garantita dalle operazioni di questa integrazione, non da
un confronto hash con una baseline precedente.

Per rigenerare la tabella assiomatica dal log reale:

```bash
python3 Collatz/Level8_CompleteCollatzConjecture/work/update_axiom_table.py
```

Per verificare gli hash, dalla directory del livello:

```bash
sha256sum -c checks/SHA256SUMS
```

## 8. Tabella completa `#print axioms`

Ogni riga riporta una delle 1.879 dichiarazioni pubbliche e gli assiomi dell'output reale. “Nessuno” significa
`does not depend on any axioms`. “Riga” è la posizione nel modulo integrato verificato.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Tipo | Riga | Assiomi |
|---:|---|---|---:|---|
| 1 | `CollatzDeltaErgodic.collatzStep` | def | 43 | Nessuno |
| 2 | `CollatzDeltaErgodic.acceleratedStep` | def | 47 | Nessuno |
| 3 | `CollatzDeltaErgodic.oddBit` | def | 51 | Nessuno |
| 4 | `CollatzDeltaErgodic.acceleratedOrbit` | def | 54 | Nessuno |
| 5 | `CollatzDeltaErgodic.parityVector` | def | 57 | Nessuno |
| 6 | `CollatzDeltaErgodic.shift` | def | 60 | Nessuno |
| 7 | `CollatzDeltaErgodic.oddCount` | def | 63 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzDeltaErgodic.cesaroMean` | def | 67 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzDeltaErgodic.thetaCrit` | def | 71 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzDeltaErgodic.OrbitBounded` | def | 74 | Nessuno |
| 11 | `CollatzDeltaErgodic.ReachesOne` | def | 77 | Nessuno |
| 12 | `CollatzDeltaErgodic.oddBit_eq_true` | theorem | 79 | propext |
| 13 | `CollatzDeltaErgodic.oddBit_zero` | theorem | 82 | Nessuno |
| 14 | `CollatzDeltaErgodic.oddBit_one` | theorem | 84 | Nessuno |
| 15 | `CollatzDeltaErgodic.collatzStep_of_even` | theorem | 86 | propext |
| 16 | `CollatzDeltaErgodic.collatzStep_of_odd` | theorem | 90 | propext |
| 17 | `CollatzDeltaErgodic.acceleratedStep_of_even` | theorem | 94 | propext |
| 18 | `CollatzDeltaErgodic.acceleratedStep_of_odd` | theorem | 98 | propext |
| 19 | `CollatzDeltaErgodic.collatzStep_eq_acceleratedStep_of_even` | theorem | 103 | propext |
| 20 | `CollatzDeltaErgodic.collatzStep_eq_two_mul_acceleratedStep_of_odd` | theorem | 108 | propext, Quot.sound |
| 21 | `CollatzDeltaErgodic.collatzStep_collatzStep_of_odd` | theorem | 114 | propext, Quot.sound |
| 22 | `CollatzDeltaErgodic.collatzStep_pos` | theorem | 120 | propext, Quot.sound |
| 23 | `CollatzDeltaErgodic.acceleratedStep_pos` | theorem | 128 | propext, Quot.sound |
| 24 | `CollatzDeltaErgodic.acceleratedStep_le_two_mul` | theorem | 137 | propext, Quot.sound |
| 25 | `CollatzDeltaErgodic.acceleratedOrbit_zero` | theorem | 146 | Nessuno |
| 26 | `CollatzDeltaErgodic.acceleratedOrbit_succ` | theorem | 149 | propext, Quot.sound |
| 27 | `CollatzDeltaErgodic.acceleratedOrbit_succ'` | theorem | 154 | Nessuno |
| 28 | `CollatzDeltaErgodic.acceleratedOrbit_add` | theorem | 159 | Nessuno |
| 29 | `CollatzDeltaErgodic.acceleratedOrbit_pos` | theorem | 164 | propext, Quot.sound |
| 30 | `CollatzDeltaErgodic.shift_parityVector` | theorem | 173 | Quot.sound |
| 31 | `CollatzDeltaErgodic.oddCount_zero` | theorem | 178 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzDeltaErgodic.oddCount_succ` | theorem | 181 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzDeltaErgodic.oddCount_le_length` | theorem | 187 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzDeltaErgodic.cesaroMean_zero` | theorem | 197 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzDeltaErgodic.cesaroMean_nonneg` | theorem | 200 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzDeltaErgodic.cesaroMean_le_one` | theorem | 204 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzDeltaErgodic.log_two_pos` | theorem | 211 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzDeltaErgodic.log_three_pos` | theorem | 213 | propext, Classical.choice, Quot.sound |
| 39 | `CollatzDeltaErgodic.thetaCrit_pos` | theorem | 215 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzDeltaErgodic.thetaCrit_lt_one` | theorem | 218 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzDeltaErgodic.thetaCrit_mem_Ioo` | theorem | 222 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzDeltaErgodic.three_rpow_thetaCrit` | theorem | 226 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzDeltaErgodic.half_lt_thetaCrit` | theorem | 237 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzDeltaErgodic.collatzStep_one` | theorem | 249 | propext |
| 45 | `CollatzDeltaErgodic.collatzStep_four` | theorem | 252 | propext |
| 46 | `CollatzDeltaErgodic.collatzStep_two` | theorem | 255 | propext |
| 47 | `CollatzDeltaErgodic.acceleratedStep_one` | theorem | 258 | propext |
| 48 | `CollatzDeltaErgodic.acceleratedStep_two` | theorem | 261 | propext |
| 49 | `CollatzDeltaErgodic.acceleratedOrbit_one_add_two` | theorem | 265 | propext, Quot.sound |
| 50 | `CollatzDeltaErgodic.acceleratedOrbit_one_le_two` | theorem | 274 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzDeltaErgodic.exists_prefix_bound` | theorem | 285 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzDeltaErgodic.orbitBounded_of_reachesOne` | theorem | 293 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzDeltaErgodic.reachesOne_one` | theorem | 310 | Nessuno |
| 54 | `CollatzDeltaErgodic.reachesOne_two` | theorem | 312 | propext, Quot.sound |
| 55 | `CollatzDeltaErgodic.reachesOne_four` | theorem | 316 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzDeltaErgodic.orbitBounded_one` | theorem | 320 | propext, Classical.choice, Quot.sound |
| 57 | `CollatzDeltaErgodic.orbitBounded_two` | theorem | 322 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzDeltaErgodic.orbitBounded_four` | theorem | 324 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzDeltaErgodic.parityPrefix` | def | 336 | Nessuno |
| 60 | `CollatzDeltaErgodic.oddBit_eq_decide` | lemma | 339 | Nessuno |
| 61 | `CollatzDeltaErgodic.parityPrefix_zero` | lemma | 342 | Quot.sound |
| 62 | `CollatzDeltaErgodic.parityPrefix_apply_zero` | lemma | 347 | propext |
| 63 | `CollatzDeltaErgodic.parityPrefix_apply_succ` | lemma | 351 | propext |
| 64 | `CollatzDeltaErgodic.parityPrefix_succ` | lemma | 355 | propext, Quot.sound |
| 65 | `CollatzDeltaErgodic.acceleratedStep_modEq_of_modEq_two_mul` | lemma | 365 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzDeltaErgodic.modEq_two_pow_succ_of_acceleratedStep_modEq` | lemma | 388 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzDeltaErgodic.parityPrefix_mod` | lemma | 417 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzDeltaErgodic.parityPrefix_eq_of_modEq` | lemma | 440 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzDeltaErgodic.parityPrefix_fin_injective` | lemma | 447 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzDeltaErgodic.parityPrefix_eq_iff_modEq` | lemma | 491 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzDeltaErgodic.parityPrefix_fin_bijective` | lemma | 504 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzDeltaErgodic.parityPrefixFinEquiv` | def | 511 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzDeltaErgodic.parityPrefixFinEquiv_apply` | lemma | 514 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzDeltaErgodic.exists_unique_parityPrefix` | lemma | 518 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzDeltaErgodic.zmodPrefix` | def | 524 | propext |
| 76 | `CollatzDeltaErgodic.zmodPrefix_natCast` | lemma | 529 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzDeltaErgodic.zmodPrefix_injective` | lemma | 535 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzDeltaErgodic.zmodPrefix_bijective` | lemma | 545 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzDeltaErgodic.parityPrefixZModEquiv` | def | 553 | propext, Classical.choice, Quot.sound |
| 80 | `CollatzDeltaErgodic.parityPrefixZModEquiv_apply` | lemma | 557 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzDeltaErgodic.zmodPrefix_eq_iff` | lemma | 560 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzDeltaErgodic.card_range_parityPrefix_eq` | lemma | 570 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzDeltaErgodic.uniform_parityPrefix_probability` | lemma | 589 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzDeltaErgodic.oddIndicatorNat` | def | 611 | Nessuno |
| 85 | `CollatzDeltaErgodic.oddCountLyapunov` | def | 614 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzDeltaErgodic.correctionSum` | def | 619 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzDeltaErgodic.correctionFactor` | def | 624 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzDeltaErgodic.correctionProduct` | def | 628 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzDeltaErgodic.oddCorrectionSum` | def | 632 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzDeltaErgodic.acceleratedStep_zero` | lemma | 636 | propext |
| 91 | `CollatzDeltaErgodic.acceleratedStep_one_le` | lemma | 639 | propext, Quot.sound |
| 92 | `CollatzDeltaErgodic.acceleratedStep_iterate_pos` | lemma | 642 | propext, Quot.sound |
| 93 | `CollatzDeltaErgodic.acceleratedStep_iterate_one_le` | lemma | 650 | propext, Quot.sound |
| 94 | `CollatzDeltaErgodic.acceleratedStep_cast_even` | lemma | 653 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzDeltaErgodic.acceleratedStep_cast_odd` | lemma | 658 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzDeltaErgodic.acceleratedStep_even` | lemma | 666 | propext |
| 97 | `CollatzDeltaErgodic.acceleratedStep_odd` | lemma | 669 | propext, Quot.sound |
| 98 | `CollatzDeltaErgodic.acceleratedStep_odd_le_two_mul` | lemma | 673 | propext, Quot.sound |
| 99 | `CollatzDeltaErgodic.acceleratedStep_cast_eq_factor` | lemma | 680 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzDeltaErgodic.acceleratedStep_iterate_eq_factorProduct` | theorem | 696 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzDeltaErgodic.log_acceleratedStep_even` | lemma | 711 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzDeltaErgodic.log_acceleratedStep_sub_log_le` | lemma | 719 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzDeltaErgodic.log_acceleratedStep_sub_log_le_two` | lemma | 745 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzDeltaErgodic.oddCountLyapunov_cast` | lemma | 767 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzDeltaErgodic.oddCorrectionSum_le_correctionSum` | lemma | 773 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzDeltaErgodic.correctionSum_le` | lemma | 784 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzDeltaErgodic.log_iterate_sub_log_le` | theorem | 800 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzDeltaErgodic.log_iterate_sub_log_le_cesaro` | theorem | 817 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzDeltaErgodic.log_iterate_sub_log_le_coarse` | theorem | 831 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzDeltaErgodic.acceleratedStep_iterate_lt_of_oddCountLyapunov_le_of_negative_coarse_slope` | theorem | 847 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzDeltaErgodic.log_iterate_le_two_count` | theorem | 877 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzDeltaErgodic.acceleratedStep_iterate_lt_of_two_oddCountLyapunov_lt` | theorem | 891 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzDeltaErgodic.acceleratedStep_iterate_le_of_two_oddCountLyapunov_le` | theorem | 907 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzDeltaErgodic.exists_acceleratedStep_iterate_lt_of_eventually_oddCountLyapunov_le` | theorem | 923 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzDeltaErgodic.prefixAverage` | def | 961 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzDeltaErgodic.tendsto_prefixAverage_of_periodic` | theorem | 1011 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzDeltaErgodic.oddReal` | def | 1045 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzDeltaErgodic.classical_orbit_one_periodic` | lemma | 1047 | propext, Quot.sound |
| 119 | `CollatzDeltaErgodic.accelerated_orbit_one_periodic` | lemma | 1056 | propext, Quot.sound |
| 120 | `CollatzDeltaErgodic.trivial_cycle_cesaro_frequency` | theorem | 1066 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzDeltaErgodic.accelerated_trivial_cycle_cesaro_frequency` | theorem | 1087 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzDeltaErgodic.accelerated_frequency_ne_classical` | theorem | 1107 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzDeltaErgodic.not_accelerated_trivial_cycle_frequency_one_third` | theorem | 1112 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzDeltaErgodic.one_third_lt_log_two_div_log_three` | theorem | 1120 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzDeltaErgodic.BoundedOrbit` | def | 1133 | Nessuno |
| 126 | `CollatzDeltaErgodic.bounded_natSequence_of_periodic` | theorem | 1137 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzDeltaErgodic.boundedOrbit_of_descent` | theorem | 1148 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzDeltaErgodic.accelerated_orbit_one_bounded` | lemma | 1185 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzDeltaErgodic.collatz_bounded_of_descent` | theorem | 1192 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzDeltaErgodic.SymbolSpace` | abbrev | 1213 | Nessuno |
| 131 | `CollatzDeltaErgodic.fairCoin` | def | 1216 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzDeltaErgodic.bernMeasure` | def | 1219 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzDeltaErgodic.fairCoin_apply_singleton` | lemma | 1230 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzDeltaErgodic.bitValue` | def | 1235 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzDeltaErgodic.fairCoin_integral_bitValue` | lemma | 1237 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzDeltaErgodic.cylinder` | def | 1242 | Nessuno |
| 137 | `CollatzDeltaErgodic.cylinder_eq_pi` | lemma | 1246 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzDeltaErgodic.measurableSet_cylinder` | lemma | 1260 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzDeltaErgodic.bernMeasure_cylinder` | lemma | 1266 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzDeltaErgodic.card_prefix_fiber_eq_one` | lemma | 1282 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzDeltaErgodic.finitePrefix_fraction_eq_cylinder` | theorem | 1299 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzDeltaErgodic.rangePrefix_fraction_eq_cylinder_of_card` | theorem | 1309 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzDeltaErgodic.measurePreserving_shift` | lemma | 1318 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzDeltaErgodic.coordinateIndicator` | def | 1328 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzDeltaErgodic.measurable_bitValue` | lemma | 1330 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzDeltaErgodic.measurable_coordinateIndicator` | lemma | 1332 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzDeltaErgodic.integrable_coordinateIndicator` | lemma | 1335 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzDeltaErgodic.identDistrib_eval` | lemma | 1341 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzDeltaErgodic.identDistrib_coordinateIndicator` | lemma | 1348 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzDeltaErgodic.iIndepFun_coordinates` | lemma | 1355 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzDeltaErgodic.iIndepFun_coordinateIndicator` | lemma | 1361 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzDeltaErgodic.integral_coordinateIndicator_zero` | lemma | 1367 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzDeltaErgodic.ae_tendsto_coordinate_average` | theorem | 1381 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzDeltaErgodic.shift_preimage_cylinder` | lemma | 1392 | Nessuno |
| 155 | `CollatzDeltaErgodic.bernMeasure_shift_preimage_cylinder` | lemma | 1396 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzDeltaErgodic.shift_iterate_apply` | lemma | 1401 | propext, Quot.sound |
| 157 | `CollatzDeltaErgodic.coordinateIndicator_eq_orbit` | lemma | 1409 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzDeltaErgodic.birkhoffAverage_eq_coordinate_average` | lemma | 1413 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzDeltaErgodic.ae_tendsto_birkhoffAverage` | theorem | 1421 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzDeltaErgodic.log_acceleratedStep_sub_log_le_seven` | lemma | 1431 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzDeltaErgodic.prefixOddSum` | def | 1456 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzDeltaErgodic.NoEarlyDescent` | def | 1460 | Nessuno |
| 163 | `CollatzDeltaErgodic.log_orbit_sub_log_le_seven` | lemma | 1463 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzDeltaErgodic.eleven_twentieth_log_neg` | lemma | 1493 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzDeltaErgodic.high_average_of_noEarlyDescent` | lemma | 1504 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzDeltaErgodic.wordPrefix` | def | 1531 | Nessuno |
| 167 | `CollatzDeltaErgodic.wordOddSum` | def | 1534 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzDeltaErgodic.symbolicAverage` | def | 1538 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzDeltaErgodic.highWords` | def | 1542 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzDeltaErgodic.symbolicHigh` | def | 1547 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzDeltaErgodic.wordOddSum_parityPrefix` | lemma | 1550 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzDeltaErgodic.symbolicAverage_eq_wordOddSum` | lemma | 1557 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzDeltaErgodic.mem_highWords` | lemma | 1563 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzDeltaErgodic.symbolicHigh_eq_preimage` | lemma | 1568 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzDeltaErgodic.preimage_wordPrefix_singleton` | lemma | 1574 | propext, Quot.sound |
| 176 | `CollatzDeltaErgodic.measureReal_cylinder` | lemma | 1585 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzDeltaErgodic.measureReal_symbolicHigh` | lemma | 1591 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzDeltaErgodic.measurable_symbolicAverage` | lemma | 1610 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzDeltaErgodic.measurableSet_symbolicHigh` | lemma | 1615 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzDeltaErgodic.tendsto_measureReal_symbolicHigh` | lemma | 1620 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzDeltaErgodic.badResidues` | def | 1642 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzDeltaErgodic.badRatio` | def | 1647 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzDeltaErgodic.badFraction` | def | 1651 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzDeltaErgodic.card_range_filter_highWords` | lemma | 1654 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzDeltaErgodic.badResidues_subset_high` | lemma | 1671 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzDeltaErgodic.card_badResidues_le_highWords` | lemma | 1682 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzDeltaErgodic.badRatio_le_measureReal_symbolicHigh` | lemma | 1687 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzDeltaErgodic.tendsto_badRatio` | lemma | 1700 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzDeltaErgodic.badFraction_le_two_badRatio` | lemma | 1707 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzDeltaErgodic.tendsto_badFraction` | lemma | 1731 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzDeltaErgodic.terras_density` | theorem | 1743 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzDeltaErgodic.oddCountLyapunov_eq_oddCount` | lemma | 1762 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzDeltaErgodic.acceleratedOrbit_eq_eulerProduct` | theorem | 1771 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzDeltaErgodic.log_acceleratedOrbit_sub_log_le_cesaro` | theorem | 1779 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzDeltaErgodic.acceleratedOrbit_lt_of_two_oddCount_lt` | theorem | 1788 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzDeltaErgodic.parityPrefix_fraction_eq_cylinder` | theorem | 1794 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzDeltaErgodic.HasOddFrequencyLimSupBelow` | def | 1813 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzDeltaErgodic.DiophantineFinitePrefixRigidity` | structure | 1819 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzDeltaErgodic.LyapunovDescentHypothesis` | def | 1826 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzDeltaErgodic.collatz_bounded_of_diophantine_rigidity_and_descent` | theorem | 1833 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzDeltaErgodic.collatz_reachesOne_of_diophantine_rigidity_and_descent` | theorem | 1850 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzSublinearEntropy.entropyGap` | def | 1920 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzSublinearEntropy.entropyGap_pos_of_ne_half` | lemma | 1922 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzSublinearEntropy.entropyGap_pos_of_lt_half` | lemma | 1926 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzSublinearEntropy.binEntropy_le_of_le_of_le_half` | lemma | 1930 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzSublinearEntropy.binEntropy_le_of_ge_of_half_le` | lemma | 1936 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzSublinearEntropy.choose_mul_pow_mul_one_sub_pow_le_one` | lemma | 1943 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzSublinearEntropy.choose_le_exp_mul_binEntropy` | lemma | 1963 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzSublinearEntropy.choose_le_exp_lower` | lemma | 2015 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzSublinearEntropy.choose_le_exp_upper` | lemma | 2033 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzSublinearEntropy.lowerTail` | def | 2052 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzSublinearEntropy.upperTail` | def | 2057 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzSublinearEntropy.mem_lowerTail` | lemma | 2061 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzSublinearEntropy.mem_upperTail` | lemma | 2066 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzSublinearEntropy.lowerTail_card_le` | lemma | 2071 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzSublinearEntropy.upperTail_card_le` | lemma | 2075 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzSublinearEntropy.sum_lowerTail_le` | lemma | 2080 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzSublinearEntropy.sum_upperTail_le` | lemma | 2098 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzSublinearEntropy.two_pow_eq_exp_mul_log_two` | lemma | 2115 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzSublinearEntropy.normalized_lowerTail_le` | lemma | 2120 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzSublinearEntropy.normalized_upperTail_le` | lemma | 2135 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzSublinearEntropy.tendsto_succ_mul_exp_neg_mul` | lemma | 2153 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzSublinearEntropy.tendsto_normalized_lowerTail` | lemma | 2163 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzSublinearEntropy.tendsto_normalized_upperTail` | lemma | 2174 | propext, Classical.choice, Quot.sound |
| 225 | `CollatzSublinearEntropy.sum_choose_upperHalf_odd` | lemma | 2186 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzSublinearEntropy.upperTail_half_odd` | lemma | 2205 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzSublinearEntropy.normalized_upperTail_half_odd` | lemma | 2226 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzSublinearEntropy.half_le_normalized_upperTail_of_lt_half` | lemma | 2240 | propext, Classical.choice, Quot.sound |
| 229 | `CollatzSublinearEntropy.exists_normalized_upperTail_exp_violation` | lemma | 2260 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzSublinearEntropy.not_normalized_upperTail_exp_bound_of_lt_half` | lemma | 2275 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzSublinearEntropy.acceleratedStep` | def | 2284 | Nessuno |
| 232 | `CollatzSublinearEntropy.oddBit` | def | 2288 | Nessuno |
| 233 | `CollatzSublinearEntropy.parityPrefix` | def | 2291 | Nessuno |
| 234 | `CollatzSublinearEntropy.oddCount` | def | 2295 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzSublinearEntropy.prefixSupport` | def | 2299 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzSublinearEntropy.dyadicBlock` | def | 2303 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzSublinearEntropy.oddCount_zero` | lemma | 2305 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzSublinearEntropy.oddCount_succ` | lemma | 2308 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzSublinearEntropy.oddBit_eq_decide` | lemma | 2314 | Nessuno |
| 240 | `CollatzSublinearEntropy.parityPrefix_zero` | lemma | 2317 | Quot.sound |
| 241 | `CollatzSublinearEntropy.parityPrefix_apply_zero` | lemma | 2322 | propext |
| 242 | `CollatzSublinearEntropy.parityPrefix_apply_succ` | lemma | 2326 | propext |
| 243 | `CollatzSublinearEntropy.parityPrefix_succ` | lemma | 2330 | propext, Quot.sound |
| 244 | `CollatzSublinearEntropy.acceleratedStep_modEq_of_modEq_two_mul` | lemma | 2339 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzSublinearEntropy.modEq_two_pow_succ_of_acceleratedStep_modEq` | lemma | 2361 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzSublinearEntropy.parityPrefix_mod` | lemma | 2388 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzSublinearEntropy.parityPrefix_eq_of_modEq` | lemma | 2410 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzSublinearEntropy.parityPrefix_fin_injective` | lemma | 2416 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzSublinearEntropy.parityPrefix_eq_iff_modEq` | lemma | 2457 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzSublinearEntropy.parityPrefix_fin_bijective` | lemma | 2469 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzSublinearEntropy.parityPrefixFinEquiv` | def | 2476 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzSublinearEntropy.parityPrefixFinEquiv_apply` | lemma | 2479 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzSublinearEntropy.exists_unique_parityPrefix` | lemma | 2483 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzSublinearEntropy.zmodPrefix` | def | 2492 | propext |
| 255 | `CollatzSublinearEntropy.zmodPrefix_natCast` | lemma | 2495 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzSublinearEntropy.zmodPrefix_injective` | lemma | 2500 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzSublinearEntropy.zmodPrefix_bijective` | lemma | 2508 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzSublinearEntropy.parityPrefixZModEquiv` | def | 2514 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzSublinearEntropy.parityPrefixZModEquiv_apply` | lemma | 2518 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzSublinearEntropy.zmodPrefix_eq_iff` | lemma | 2521 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzSublinearEntropy.prefix_eq_of_support_eq` | lemma | 2530 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzSublinearEntropy.oddCount_eq_card_prefixSupport` | lemma | 2539 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzSublinearEntropy.card_range_oddCount_eq` | theorem | 2546 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzSublinearEntropy.parityPrefix_add_two_pow` | lemma | 2577 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzSublinearEntropy.oddCount_add_two_pow` | lemma | 2582 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzSublinearEntropy.dyadicBlock_eq_image` | lemma | 2588 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzSublinearEntropy.card_dyadicBlock` | theorem | 2600 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzSublinearEntropy.card_dyadicBlock_oddCount_eq` | theorem | 2610 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzSublinearEntropy.card_zmod_oddCount_eq` | theorem | 2622 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzSublinearEntropy.oddCount_le_length` | lemma | 2656 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzSublinearEntropy.card_dyadicBlock_oddCount_lt` | theorem | 2664 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzSublinearEntropy.card_dyadicBlock_le_oddCount` | theorem | 2685 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzSublinearEntropy.realLowerOddTail` | def | 2711 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzSublinearEntropy.realUpperOddTail` | def | 2716 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzSublinearEntropy.realLowerOddTail_eq_ceil` | lemma | 2720 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzSublinearEntropy.realUpperOddTail_eq_ceil` | lemma | 2727 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzSublinearEntropy.card_realLowerOddTail` | theorem | 2735 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzSublinearEntropy.card_realUpperOddTail` | theorem | 2742 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzSublinearEntropy.realUpperOddTail_fraction` | theorem | 2748 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzSublinearEntropy.card_Ico_two_pow_oddCount_eq` | theorem | 2756 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzSublinearEntropy.card_dyadicBlock_oddCount_zero` | theorem | 2762 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzSublinearEntropy.card_dyadicBlock_oddCount_self` | theorem | 2766 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzSublinearEntropy.card_dyadicBlock_oddCount_eq_zero_of_lt` | theorem | 2771 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzSublinearEntropy.binaryShannonEntropy` | def | 2778 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzSublinearEntropy.binaryShannonEntropy_eq_binEntropy` | lemma | 2782 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzSublinearEntropy.binaryShannonEntropy_nonneg` | lemma | 2796 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzSublinearEntropy.binaryShannonEntropy_le_logTwo` | lemma | 2802 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzSublinearEntropy.binaryShannonEntropy_half` | lemma | 2810 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzSublinearEntropy.choose_le_exp_mul_binaryShannonEntropy` | lemma | 2816 | propext, Classical.choice, Quot.sound |
| 290 | `CollatzSublinearEntropy.sum_upperTail_le_binaryShannonEntropy` | lemma | 2832 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzSublinearEntropy.binaryEntropyGap` | def | 2840 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzSublinearEntropy.binaryEntropyGap_pos` | lemma | 2843 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzSublinearEntropy.acceleratedOrbit` | def | 2857 | Nessuno |
| 294 | `CollatzSublinearEntropy.acceleratedOrbit_zero` | lemma | 2859 | Nessuno |
| 295 | `CollatzSublinearEntropy.acceleratedOrbit_succ` | lemma | 2861 | propext, Quot.sound |
| 296 | `CollatzSublinearEntropy.oddCountRecursive` | def | 2867 | Nessuno |
| 297 | `CollatzSublinearEntropy.T_two_mul_add` | theorem | 2872 | propext, Quot.sound |
| 298 | `CollatzSublinearEntropy.T_iterate_affine` | theorem | 2883 | propext, Quot.sound |
| 299 | `CollatzSublinearEntropy.oddCountRecursive_add_two_pow_mul` | theorem | 2901 | propext, Quot.sound |
| 300 | `CollatzSublinearEntropy.two_pow_mul_T_iterate_add_le` | theorem | 2917 | propext, Classical.choice, Quot.sound |
| 301 | `CollatzSublinearEntropy.T_iterate_lt_three_pow` | theorem | 2938 | propext, Classical.choice, Quot.sound |
| 302 | `CollatzSublinearEntropy.sum_pow_oddCountRecursive` | theorem | 2952 | propext, Classical.choice, Quot.sound |
| 303 | `CollatzSublinearEntropy.thetaKorec` | def | 2972 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzSublinearEntropy.beta` | def | 2975 | propext, Classical.choice, Quot.sound |
| 305 | `CollatzSublinearEntropy.cTheta` | def | 2978 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzSublinearEntropy.log_two_pos` | lemma | 2980 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzSublinearEntropy.log_three_pos` | lemma | 2981 | propext, Classical.choice, Quot.sound |
| 308 | `CollatzSublinearEntropy.thetaKorec_pos` | lemma | 2983 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzSublinearEntropy.thetaKorec_lt_one` | lemma | 2986 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzSublinearEntropy.beta_gt_half` | lemma | 2994 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzSublinearEntropy.theta_pos_of_korec_lt` | lemma | 2999 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzSublinearEntropy.beta_thetaKorec` | lemma | 3004 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzSublinearEntropy.cTheta_pos` | lemma | 3008 | propext, Classical.choice, Quot.sound |
| 314 | `CollatzSublinearEntropy.cTheta_lt_half` | lemma | 3012 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzSublinearEntropy.cTheta_mem_Ioo` | lemma | 3019 | propext, Classical.choice, Quot.sound |
| 316 | `CollatzSublinearEntropy.exists_tilt` | theorem | 3024 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzSublinearEntropy.badRes` | def | 3063 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzSublinearEntropy.card_badRes_mul_le` | theorem | 3068 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzSublinearEntropy.iterate_lt_rpow_of_good` | theorem | 3096 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzSublinearEntropy.NoSublinearDescent` | def | 3117 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzSublinearEntropy.badBlock` | def | 3121 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzSublinearEntropy.badBlockFraction` | def | 3126 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzSublinearEntropy.card_dyadicBox` | lemma | 3129 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzSublinearEntropy.badBlockFraction_eq_card_div_card` | lemma | 3134 | propext, Classical.choice, Quot.sound |
| 325 | `CollatzSublinearEntropy.badBlockFraction_nonneg` | lemma | 3140 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzSublinearEntropy.badBlockFraction_le_one` | lemma | 3144 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzSublinearEntropy.badBlockFraction_zero` | lemma | 3159 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzSublinearEntropy.mem_badRes_of_mem_badBlock` | lemma | 3164 | propext, Classical.choice, Quot.sound |
| 329 | `CollatzSublinearEntropy.badBlock_subset_image` | lemma | 3180 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzSublinearEntropy.card_badBlock_le` | lemma | 3188 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzSublinearEntropy.tilt` | def | 3194 | propext, Classical.choice, Quot.sound |
| 332 | `CollatzSublinearEntropy.one_lt_tilt` | lemma | 3197 | propext, Classical.choice, Quot.sound |
| 333 | `CollatzSublinearEntropy.tilt_pos` | lemma | 3200 | propext, Classical.choice, Quot.sound |
| 334 | `CollatzSublinearEntropy.tilt_estimate` | lemma | 3203 | propext, Classical.choice, Quot.sound |
| 335 | `CollatzSublinearEntropy.decayRatio` | def | 3208 | propext, Classical.choice, Quot.sound |
| 336 | `CollatzSublinearEntropy.decayRatio_pos` | lemma | 3211 | propext, Classical.choice, Quot.sound |
| 337 | `CollatzSublinearEntropy.decayRatio_lt_one` | lemma | 3217 | propext, Classical.choice, Quot.sound |
| 338 | `CollatzSublinearEntropy.badBlockFraction_le_tilt` | lemma | 3223 | propext, Classical.choice, Quot.sound |
| 339 | `CollatzSublinearEntropy.chernoffDelta0` | def | 3256 | propext, Classical.choice, Quot.sound |
| 340 | `CollatzSublinearEntropy.chernoffDelta0_pos` | lemma | 3259 | propext, Classical.choice, Quot.sound |
| 341 | `CollatzSublinearEntropy.korecDelta` | def | 3264 | propext, Classical.choice, Quot.sound |
| 342 | `CollatzSublinearEntropy.korecK0` | def | 3268 | propext, Classical.choice, Quot.sound |
| 343 | `CollatzSublinearEntropy.korecDelta_pos` | lemma | 3270 | propext, Classical.choice, Quot.sound |
| 344 | `CollatzSublinearEntropy.tilt_le_korecK0` | lemma | 3274 | propext, Classical.choice, Quot.sound |
| 345 | `CollatzSublinearEntropy.exp_neg_chernoffDelta0` | lemma | 3278 | propext, Classical.choice, Quot.sound |
| 346 | `CollatzSublinearEntropy.badBlockFraction_le_exp` | theorem | 3286 | propext, Classical.choice, Quot.sound |
| 347 | `CollatzSublinearEntropy.badBlockFraction_le_chernoff_exp_of_k0_le` | theorem | 3346 | propext, Classical.choice, Quot.sound |
| 348 | `CollatzSublinearEntropy.korec_box_quantitative` | theorem | 3367 | propext, Classical.choice, Quot.sound |
| 349 | `CollatzSublinearEntropy.korec_dyadic_exp` | theorem | 3376 | propext, Classical.choice, Quot.sound |
| 350 | `CollatzSublinearEntropy.BoxQuantBadDyadic` | def | 3386 | propext, Classical.choice, Quot.sound |
| 351 | `CollatzSublinearEntropy.BoxAsBadDyadic` | def | 3391 | propext, Classical.choice, Quot.sound |
| 352 | `CollatzSublinearEntropy.boxQuantBadDyadic` | theorem | 3394 | propext, Classical.choice, Quot.sound |
| 353 | `CollatzSublinearEntropy.tendsto_korec_majorant` | lemma | 3398 | propext, Classical.choice, Quot.sound |
| 354 | `CollatzSublinearEntropy.tendsto_badBlockFraction` | theorem | 3423 | propext, Classical.choice, Quot.sound |
| 355 | `CollatzSublinearEntropy.boxAsBadDyadic` | theorem | 3430 | propext, Classical.choice, Quot.sound |
| 356 | `CollatzSublinearEntropy.goodBlock` | def | 3435 | propext, Classical.choice, Quot.sound |
| 357 | `CollatzSublinearEntropy.goodBlockFraction` | def | 3440 | propext, Classical.choice, Quot.sound |
| 358 | `CollatzSublinearEntropy.card_goodBlock_add_badBlock` | lemma | 3443 | propext, Classical.choice, Quot.sound |
| 359 | `CollatzSublinearEntropy.goodBlockFraction_eq_one_sub` | lemma | 3452 | propext, Classical.choice, Quot.sound |
| 360 | `CollatzSublinearEntropy.mem_goodBlock_iff` | lemma | 3464 | propext, Classical.choice, Quot.sound |
| 361 | `CollatzSublinearEntropy.tendsto_goodBlockFraction` | theorem | 3483 | propext, Classical.choice, Quot.sound |
| 362 | `CollatzSublinearEntropy.korec_dyadic_density_one` | theorem | 3491 | propext, Classical.choice, Quot.sound |
| 363 | `CollatzSublinearEntropy.oddReal` | def | 3504 | propext, Classical.choice, Quot.sound |
| 364 | `CollatzSublinearEntropy.acceleratedStep_cast_even` | lemma | 3506 | propext, Classical.choice, Quot.sound |
| 365 | `CollatzSublinearEntropy.acceleratedStep_cast_odd` | lemma | 3511 | propext, Classical.choice, Quot.sound |
| 366 | `CollatzSublinearEntropy.log_acceleratedStep_even` | lemma | 3519 | propext, Classical.choice, Quot.sound |
| 367 | `CollatzSublinearEntropy.log_acceleratedStep_sub_log_le_sublinear` | lemma | 3526 | propext, Classical.choice, Quot.sound |
| 368 | `CollatzSublinearEntropy.log_acceleratedOrbit_sub_log_le_sublinear` | theorem | 3556 | propext, Classical.choice, Quot.sound |
| 369 | `CollatzSublinearEntropy.oddCountRecursive_eq_oddCount` | lemma | 3600 | propext, Classical.choice, Quot.sound |
| 370 | `CollatzSublinearEntropy.beta_lt_one` | lemma | 3610 | propext, Classical.choice, Quot.sound |
| 371 | `CollatzSublinearEntropy.korecEntropyC` | def | 3618 | propext, Classical.choice, Quot.sound |
| 372 | `CollatzSublinearEntropy.korecEntropyGap` | def | 3621 | propext, Classical.choice, Quot.sound |
| 373 | `CollatzSublinearEntropy.korecEntropyK0` | def | 3626 | propext, Classical.choice, Quot.sound |
| 374 | `CollatzSublinearEntropy.half_lt_korecEntropyC` | lemma | 3629 | propext, Classical.choice, Quot.sound |
| 375 | `CollatzSublinearEntropy.korecEntropyC_lt_beta` | lemma | 3635 | propext, Classical.choice, Quot.sound |
| 376 | `CollatzSublinearEntropy.korecEntropyC_lt_one` | lemma | 3641 | propext, Classical.choice, Quot.sound |
| 377 | `CollatzSublinearEntropy.korecEntropyGap_pos` | lemma | 3647 | propext, Classical.choice, Quot.sound |
| 378 | `CollatzSublinearEntropy.korecEntropyK0_pos` | lemma | 3652 | propext, Classical.choice, Quot.sound |
| 379 | `CollatzSublinearEntropy.one_div_le_beta_sub_korecEntropyC` | lemma | 3657 | propext, Classical.choice, Quot.sound |
| 380 | `CollatzSublinearEntropy.korecEntropyC_mul_lt_oddCountRecursive` | lemma | 3670 | propext, Classical.choice, Quot.sound |
| 381 | `CollatzSublinearEntropy.card_badBlock_le_realUpperOddTail` | lemma | 3690 | propext, Classical.choice, Quot.sound |
| 382 | `CollatzSublinearEntropy.sum_realUpperOddTail_eq_upperTail` | lemma | 3713 | propext, Classical.choice, Quot.sound |
| 383 | `CollatzSublinearEntropy.badBlockFraction_le_entropyGap_exp` | theorem | 3722 | propext, Classical.choice, Quot.sound |
| 384 | `CollatzSublinearEntropy.korecEntropyGap_eq_binaryEntropyGap` | lemma | 3749 | propext, Classical.choice, Quot.sound |
| 385 | `CollatzSublinearEntropy.badBlockFraction_le_requestedEntropyGap_exp` | theorem | 3758 | propext, Classical.choice, Quot.sound |
| 386 | `CollatzSublinearEntropy.korec_dyadic_entropy_exp` | theorem | 3767 | propext, Classical.choice, Quot.sound |
| 387 | `CollatzSublinearEntropy.exists_korecEntropyDecay` | theorem | 3779 | propext, Classical.choice, Quot.sound |
| 388 | `CollatzSublinearEntropy.BoxQuantDyadic` | def | 3789 | propext, Classical.choice, Quot.sound |
| 389 | `CollatzSublinearEntropy.BoxAsDyadic` | def | 3794 | propext, Classical.choice, Quot.sound |
| 390 | `CollatzSublinearEntropy.BoxAsDyadicFamily` | def | 3798 | propext, Classical.choice, Quot.sound |
| 391 | `CollatzSublinearEntropy.goodBlock_eq_filter` | lemma | 3801 | propext, Classical.choice, Quot.sound |
| 392 | `CollatzSublinearEntropy.exists_boxQuantDyadic_korec` | theorem | 3809 | propext, Classical.choice, Quot.sound |
| 393 | `CollatzSublinearEntropy.boxAsDyadicFamily_korec` | theorem | 3822 | propext, Classical.choice, Quot.sound |
| 394 | `CollatzSublinearEntropy.boxAsDyadic_korec` | theorem | 3831 | propext, Classical.choice, Quot.sound |
| 395 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.acceleratedStep` | def | 3896 | Nessuno |
| 396 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.oddBit` | def | 3900 | Nessuno |
| 397 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.acceleratedOrbit` | def | 3903 | Nessuno |
| 398 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityVector` | def | 3906 | Nessuno |
| 399 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.acceleratedStep_of_even` | theorem | 3908 | propext |
| 400 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.acceleratedStep_of_odd` | theorem | 3912 | propext |
| 401 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.acceleratedOrbit_zero` | theorem | 3916 | Nessuno |
| 402 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.acceleratedOrbit_succ` | theorem | 3918 | propext, Quot.sound |
| 403 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefix` | def | 3922 | Nessuno |
| 404 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.oddBit_eq_decide` | lemma | 3925 | Nessuno |
| 405 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefix_zero` | lemma | 3928 | Quot.sound |
| 406 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefix_apply_zero` | lemma | 3933 | propext |
| 407 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefix_apply_succ` | lemma | 3937 | propext |
| 408 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefix_succ` | lemma | 3941 | propext, Quot.sound |
| 409 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.acceleratedStep_modEq_of_modEq_two_mul` | lemma | 3951 | propext, Classical.choice, Quot.sound |
| 410 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.modEq_two_pow_succ_of_acceleratedStep_modEq` | lemma | 3974 | propext, Classical.choice, Quot.sound |
| 411 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefix_mod` | lemma | 4003 | propext, Classical.choice, Quot.sound |
| 412 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefix_eq_of_modEq` | lemma | 4026 | propext, Classical.choice, Quot.sound |
| 413 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefix_fin_injective` | lemma | 4033 | propext, Classical.choice, Quot.sound |
| 414 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefix_eq_iff_modEq` | lemma | 4077 | propext, Classical.choice, Quot.sound |
| 415 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefix_fin_bijective` | lemma | 4090 | propext, Classical.choice, Quot.sound |
| 416 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefixFinEquiv` | def | 4097 | propext, Classical.choice, Quot.sound |
| 417 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefixFinEquiv_apply` | lemma | 4100 | propext, Classical.choice, Quot.sound |
| 418 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.exists_unique_parityPrefix` | lemma | 4104 | propext, Classical.choice, Quot.sound |
| 419 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.zmodPrefix` | def | 4110 | propext |
| 420 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.zmodPrefix_natCast` | lemma | 4115 | propext, Classical.choice, Quot.sound |
| 421 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.zmodPrefix_injective` | lemma | 4121 | propext, Classical.choice, Quot.sound |
| 422 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.zmodPrefix_bijective` | lemma | 4133 | propext, Classical.choice, Quot.sound |
| 423 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefixZModEquiv` | def | 4141 | propext, Classical.choice, Quot.sound |
| 424 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.parityPrefixZModEquiv_apply` | lemma | 4145 | propext, Classical.choice, Quot.sound |
| 425 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.zmodPrefix_eq_iff` | lemma | 4148 | propext, Classical.choice, Quot.sound |
| 426 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.proj2Adic` | def | 4159 | propext, Quot.sound |
| 427 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.proj2Adic_apply` | theorem | 4162 | propext, Quot.sound |
| 428 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.proj2Adic_natCast` | theorem | 4165 | propext, Quot.sound |
| 429 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.proj2Adic_self` | theorem | 4170 | propext, Quot.sound |
| 430 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.proj2Adic_comp` | theorem | 4176 | propext, Quot.sound |
| 431 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.proj2Adic_surjective` | theorem | 4181 | propext, Quot.sound |
| 432 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.isUnit_three` | theorem | 4186 | propext, Classical.choice, Quot.sound |
| 433 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.isUnit_three_pow` | theorem | 4192 | propext, Classical.choice, Quot.sound |
| 434 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.proj2Adic_inv_of_isUnit` | theorem | 4196 | propext, Classical.choice, Quot.sound |
| 435 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.wordOdds` | def | 4204 | Nessuno |
| 436 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.wordOdds_zero` | theorem | 4208 | Nessuno |
| 437 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.wordOdds_succ_of_false` | theorem | 4210 | propext |
| 438 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.wordOdds_succ_of_true` | theorem | 4214 | propext |
| 439 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.wordCorrection` | def | 4219 | propext |
| 440 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.wordCorrection_zero` | theorem | 4224 | propext |
| 441 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.wordCorrection_succ_of_false` | theorem | 4226 | propext |
| 442 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.wordCorrection_succ_of_true` | theorem | 4230 | propext |
| 443 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.wordOdds_eq_of_prefix` | theorem | 4235 | propext |
| 444 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.wordCorrection_eq_of_prefix` | theorem | 4245 | propext |
| 445 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.two_pow_mul_orbit_eq_three_pow_mul_add_wordCorrection` | theorem | 4256 | propext, Classical.choice, Quot.sound |
| 446 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.cycle_eq_add_word` | theorem | 4299 | propext, Classical.choice, Quot.sound |
| 447 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.cycle_eq_subZ_word` | theorem | 4308 | propext, Classical.choice, Quot.sound |
| 448 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.two_pow_cast_self` | theorem | 4319 | propext, Quot.sound |
| 449 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.modular_prefix_formula` | theorem | 4324 | propext, Classical.choice, Quot.sound |
| 450 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.eulerLagariasResidue` | def | 4336 | propext, Quot.sound |
| 451 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.eulerLagariasResidue_equation` | theorem | 4341 | propext, Classical.choice, Quot.sound |
| 452 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.eulerLagariasResidue_parityVector` | theorem | 4357 | propext, Classical.choice, Quot.sound |
| 453 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.eq_eulerLagariasResidue_of_equation` | theorem | 4366 | propext, Classical.choice, Quot.sound |
| 454 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.eulerLagariasResidue_eq_natCast_of_prefix` | theorem | 4379 | propext, Classical.choice, Quot.sound |
| 455 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.zmodPrefix_eulerLagariasResidue` | theorem | 4395 | propext, Classical.choice, Quot.sound |
| 456 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.zmodPrefix_eq_iff_eq_eulerLagariasResidue` | theorem | 4403 | propext, Classical.choice, Quot.sound |
| 457 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.exists_unique_eulerLagariasResidue` | theorem | 4415 | propext, Classical.choice, Quot.sound |
| 458 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.eulerLagariasResidue_zero` | theorem | 4423 | propext, Quot.sound |
| 459 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.zmodPrefix_proj2Adic` | theorem | 4431 | propext, Classical.choice, Quot.sound |
| 460 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.proj2Adic_eulerLagariasResidue` | theorem | 4440 | propext, Classical.choice, Quot.sound |
| 461 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.proj2Adic_eulerLagariasResidue_zero` | theorem | 4446 | propext, Classical.choice, Quot.sound |
| 462 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.IsCoherent2AdicFamily` | def | 4451 | propext, Quot.sound |
| 463 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.isCoherent2AdicFamily_eulerLagariasResidue` | theorem | 4455 | propext, Classical.choice, Quot.sound |
| 464 | `Collatz2AdicFinitaryBridge.CollatzTwoAdicFinitary.proj2Adic_inv_three_pow` | theorem | 4461 | propext, Classical.choice, Quot.sound |
| 465 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.acceleratedStep` | def | 4471 | Nessuno |
| 466 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.acceleratedOrbit` | def | 4475 | Nessuno |
| 467 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.acceleratedOrbit_zero` | theorem | 4477 | Nessuno |
| 468 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.acceleratedOrbit_succ` | theorem | 4479 | propext, Quot.sound |
| 469 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.acceleratedStep_of_even` | theorem | 4483 | propext |
| 470 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.acceleratedStep_of_odd` | theorem | 4486 | propext |
| 471 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.Coherent2AdicInt` | structure | 4501 | propext, Quot.sound |
| 472 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.Coherent2AdicInt.ext` | theorem | 4509 | propext, Quot.sound |
| 473 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.Coherent2AdicInt.residue_zero_eq_zero` | theorem | 4520 | propext, Quot.sound |
| 474 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.Coherent2AdicInt.castHom_val` | theorem | 4528 | propext, Quot.sound |
| 475 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.Coherent2AdicInt.val_modEq` | theorem | 4535 | propext, Classical.choice, Quot.sound |
| 476 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natTo2Adic` | def | 4543 | propext, Quot.sound |
| 477 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natTo2Adic_residue` | theorem | 4548 | propext, Quot.sound |
| 478 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natTo2Adic_injective` | theorem | 4553 | propext, Quot.sound |
| 479 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natTo2Adic_inj` | theorem | 4563 | propext, Quot.sound |
| 480 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.IsFinitary` | def | 4568 | propext, Quot.sound |
| 481 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.HasNaturalResidueTail` | def | 4571 | propext, Quot.sound |
| 482 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.isFinitary_iff_hasNaturalResidueTail` | theorem | 4577 | propext, Quot.sound |
| 483 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.eq_natTo2Adic_of_residue_tail` | theorem | 4595 | propext, Quot.sound |
| 484 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natCast_div_two_eq_of_modEq` | theorem | 4613 | propext, Classical.choice, Quot.sound |
| 485 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.twoAdicStepResidue` | def | 4623 | propext, Quot.sound |
| 486 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.Coherent2AdicInt.two_dvd_val_of_residue_one_eq_zero` | theorem | 4632 | propext, Classical.choice, Quot.sound |
| 487 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.Coherent2AdicInt.two_dvd_three_mul_val_add_one_of_residue_one_ne_zero` | theorem | 4640 | propext, Classical.choice, Quot.sound |
| 488 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.twoAdicStep` | def | 4659 | propext, Classical.choice, Quot.sound |
| 489 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.twoAdicStep_residue` | theorem | 4674 | propext, Classical.choice, Quot.sound |
| 490 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.twoAdicStep_natTo2Adic` | theorem | 4680 | propext, Classical.choice, Quot.sound |
| 491 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.twoAdicOrbit` | def | 4713 | propext, Classical.choice, Quot.sound |
| 492 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.twoAdicOrbit_zero` | theorem | 4716 | propext, Classical.choice, Quot.sound |
| 493 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.twoAdicOrbit_succ` | theorem | 4718 | propext, Classical.choice, Quot.sound |
| 494 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.twoAdicOrbit_natTo2Adic` | theorem | 4723 | propext, Classical.choice, Quot.sound |
| 495 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.IsFinitary.twoAdicStep` | theorem | 4731 | propext, Classical.choice, Quot.sound |
| 496 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.IsFinitary.twoAdicOrbit` | theorem | 4737 | propext, Classical.choice, Quot.sound |
| 497 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.HasBoundedResidues` | def | 4744 | propext, Quot.sound |
| 498 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.isFinitary_iff_hasBoundedResidues` | theorem | 4751 | propext, Quot.sound |
| 499 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.negOneTo2Adic` | def | 4770 | propext, Quot.sound |
| 500 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.negOneTo2Adic_residue_one` | theorem | 4775 | propext, Classical.choice, Quot.sound |
| 501 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.negOneTo2Adic_not_isFinitary` | theorem | 4782 | propext, Quot.sound |
| 502 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.not_isFinitary_of_residue_one_agreement` | theorem | 4799 | propext, Classical.choice, Quot.sound |
| 503 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.periodicLambda` | def | 4826 | propext |
| 504 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.affineStep` | def | 4829 | propext, Classical.choice, Quot.sound |
| 505 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.affineRun` | def | 4833 | propext, Classical.choice, Quot.sound |
| 506 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.wordOdds` | def | 4838 | Nessuno |
| 507 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.wordCorrection` | def | 4844 | propext |
| 508 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.affineRun_zero` | theorem | 4850 | propext, Classical.choice, Quot.sound |
| 509 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.wordOdds_zero` | theorem | 4851 | Nessuno |
| 510 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.wordCorrection_zero` | theorem | 4852 | propext |
| 511 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.two_pow_mul_affineRun` | theorem | 4855 | propext, Classical.choice, Quot.sound |
| 512 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.cycle_equation_of_affine_fixed` | theorem | 4884 | propext, Classical.choice, Quot.sound |
| 513 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.affine_fixed_of_cycle_equation` | theorem | 4898 | propext, Classical.choice, Quot.sound |
| 514 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.exists_int_affine_fixed_iff_lambda_dvd_correction` | theorem | 4913 | propext, Classical.choice, Quot.sound |
| 515 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.odd_periodicLambda` | theorem | 4923 | propext, Classical.choice, Quot.sound |
| 516 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.periodicLambda_ne_zero` | theorem | 4929 | propext, Classical.choice, Quot.sound |
| 517 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.isUnit_periodicLambda_zmod` | theorem | 4937 | propext, Classical.choice, Quot.sound |
| 518 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.periodicResidue` | def | 4945 | propext, Quot.sound |
| 519 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.lambda_mul_periodicResidue` | theorem | 4950 | propext, Classical.choice, Quot.sound |
| 520 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.residueProj` | def | 4957 | propext, Quot.sound |
| 521 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.IsDyadicCoherent` | def | 4961 | propext, Quot.sound |
| 522 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.periodicResidue_at_zero` | theorem | 4966 | propext, Quot.sound |
| 523 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.isDyadicCoherent_periodicResidue` | theorem | 4973 | propext, Classical.choice, Quot.sound |
| 524 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.exists_int_cast_periodicResidue_iff_lambda_dvd` | theorem | 4988 | propext, Classical.choice, Quot.sound |
| 525 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.wordCorrection_nonneg` | theorem | 5019 | propext, Classical.choice, Quot.sound |
| 526 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.wordCorrection_pos_of_wordOdds_pos` | theorem | 5032 | propext, Classical.choice, Quot.sound |
| 527 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.affine_fixed_unique` | theorem | 5048 | propext, Classical.choice, Quot.sound |
| 528 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.affineRun_canonicalRational` | theorem | 5061 | propext, Classical.choice, Quot.sound |
| 529 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.canonicalRational_pos` | theorem | 5081 | propext, Classical.choice, Quot.sound |
| 530 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.int_affine_fixed_pos` | theorem | 5090 | propext, Classical.choice, Quot.sound |
| 531 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.wordResidue` | def | 5099 | propext, Quot.sound |
| 532 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.lambda_mul_wordResidue` | theorem | 5104 | propext, Classical.choice, Quot.sound |
| 533 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.isDyadicCoherent_wordResidue` | theorem | 5110 | propext, Classical.choice, Quot.sound |
| 534 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.exists_int_affine_fixed_iff_exists_int_cast_wordResidue` | theorem | 5117 | propext, Classical.choice, Quot.sound |
| 535 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.exists_pos_int_affine_fixed_iff_lambda_dvd_correction` | theorem | 5126 | propext, Classical.choice, Quot.sound |
| 536 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.EvenDenominatorForm` | def | 5174 | propext, Classical.choice, Quot.sound |
| 537 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.evenDenominatorForm_affineStep` | theorem | 5178 | propext, Classical.choice, Quot.sound |
| 538 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.evenDenominatorForm_affineRun` | theorem | 5198 | propext, Classical.choice, Quot.sound |
| 539 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.not_evenDenominatorForm_intCast` | theorem | 5206 | propext, Classical.choice, Quot.sound |
| 540 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.affineRun_succ_head` | theorem | 5216 | propext, Classical.choice, Quot.sound |
| 541 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.MatchesParityBit` | def | 5229 | propext |
| 542 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.RealizesParityWord` | def | 5232 | propext, Classical.choice, Quot.sound |
| 543 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.affineStep_true_of_odd` | theorem | 5240 | propext, Classical.choice, Quot.sound |
| 544 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.affineStep_false_of_even` | theorem | 5251 | propext, Classical.choice, Quot.sound |
| 545 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.evenDenominatorForm_oddStep_of_even` | theorem | 5261 | propext, Classical.choice, Quot.sound |
| 546 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.evenDenominatorForm_evenStep_of_odd` | theorem | 5273 | propext, Classical.choice, Quot.sound |
| 547 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.realizesParityWord_of_affineRun_int` | theorem | 5281 | propext, Classical.choice, Quot.sound |
| 548 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.realizesParityWord_of_affine_fixed` | theorem | 5319 | propext, Classical.choice, Quot.sound |
| 549 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.integerAcceleratedStep` | def | 5325 | Nessuno |
| 550 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.integerAcceleratedOrbit` | def | 5329 | Nessuno |
| 551 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.integerAcceleratedOrbit_zero` | theorem | 5331 | Nessuno |
| 552 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.integerAcceleratedOrbit_succ` | theorem | 5333 | Nessuno |
| 553 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.IsActualParityWord` | def | 5339 | propext |
| 554 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.cast_integerAcceleratedStep_of_matches` | theorem | 5344 | propext, Classical.choice, Quot.sound |
| 555 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.integerAcceleratedStep_eq_of_matches` | theorem | 5367 | propext, Classical.choice, Quot.sound |
| 556 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.affineRun_eq_cast_integerOrbit_of_realizes` | theorem | 5376 | propext, Classical.choice, Quot.sound |
| 557 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.isActualParityWord_of_realizes` | theorem | 5393 | propext, Classical.choice, Quot.sound |
| 558 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.realizesParityWord_of_isActualParityWord` | theorem | 5409 | propext, Classical.choice, Quot.sound |
| 559 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.realizesParityWord_iff_isActualParityWord` | theorem | 5428 | propext, Classical.choice, Quot.sound |
| 560 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.affine_fixed_iff_integer_cycle_and_parity` | theorem | 5434 | propext, Classical.choice, Quot.sound |
| 561 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.exists_pos_int_cycle_with_parity_iff_lambda_dvd_correction` | theorem | 5452 | propext, Classical.choice, Quot.sound |
| 562 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natAcceleratedStep` | def | 5470 | Nessuno |
| 563 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natAcceleratedOrbit` | def | 5474 | Nessuno |
| 564 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natAcceleratedOrbit_zero` | theorem | 5476 | Nessuno |
| 565 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natAcceleratedOrbit_succ` | theorem | 5478 | Nessuno |
| 566 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natCast_natAcceleratedStep` | theorem | 5483 | propext, Quot.sound |
| 567 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natCast_natAcceleratedOrbit` | theorem | 5497 | propext, Quot.sound |
| 568 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.exists_pos_nat_cycle_with_parity_iff_lambda_dvd_correction` | theorem | 5507 | propext, Classical.choice, Quot.sound |
| 569 | `Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.exists_pos_nat_cycle_with_parity_iff_exists_int_cast_wordResidue` | theorem | 5539 | propext, Classical.choice, Quot.sound |
| 570 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.Program` | abbrev | 5572 | Nessuno |
| 571 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.bitProgram` | def | 5575 | propext |
| 572 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.zeroProgram` | def | 5578 | Nessuno |
| 573 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.IsFinitaryProgram` | def | 5581 | Nessuno |
| 574 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.IsPositiveFinitaryProgram` | def | 5585 | Nessuno |
| 575 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.prefixCode` | def | 5589 | propext |
| 576 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.prefixCode_zero` | theorem | 5593 | propext |
| 577 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.bitProgram_zero` | theorem | 5595 | propext, Quot.sound |
| 578 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.testBit_prefixCode` | theorem | 5600 | propext, Classical.choice, Quot.sound |
| 579 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.isFinitaryProgram_bitProgram` | theorem | 5624 | propext, Classical.choice, Quot.sound |
| 580 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.isFinitaryProgram_iff_exists_bitProgram` | theorem | 5631 | propext, Classical.choice, Quot.sound |
| 581 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.bitProgram_injective` | theorem | 5646 | propext, Quot.sound |
| 582 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.bitProgram_eq_zero_iff` | theorem | 5652 | propext, Quot.sound |
| 583 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.isPositiveFinitaryProgram_iff_exists_bitProgram` | theorem | 5662 | propext, Classical.choice, Quot.sound |
| 584 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.BoxFinitary` | def | 5680 | Nessuno |
| 585 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.BoxPointwise` | def | 5684 | propext |
| 586 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.boxFinitary_iff_boxPointwise` | theorem | 5689 | propext, Classical.choice, Quot.sound |
| 587 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.boxFinitary_iff_boxPointwise_of_natImage` | theorem | 5703 | Nessuno |
| 588 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.all_finitary_box_is_stronger_than_positive_pointwise` | theorem | 5717 | propext, Quot.sound |
| 589 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.trueCount` | def | 5729 | propext, Classical.choice, Quot.sound |
| 590 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.cesaroFrequency` | def | 5733 | propext, Classical.choice, Quot.sound |
| 591 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.IsErgodicTypicalAt` | def | 5737 | propext, Classical.choice, Quot.sound |
| 592 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.IsErgodicTypical` | def | 5742 | propext, Classical.choice, Quot.sound |
| 593 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.HasUpperFrequencyBelow` | def | 5746 | propext, Classical.choice, Quot.sound |
| 594 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.trueCount_eq_of_tail_false` | theorem | 5750 | propext, Classical.choice, Quot.sound |
| 595 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.trueCount_eventually_constant_of_finitary` | theorem | 5761 | propext, Classical.choice, Quot.sound |
| 596 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.cesaroFrequency_eventually_eq` | theorem | 5770 | propext, Classical.choice, Quot.sound |
| 597 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.tendsto_cesaroFrequency_of_finitary` | theorem | 5778 | propext, Classical.choice, Quot.sound |
| 598 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.limsup_cesaroFrequency_of_finitary` | theorem | 5784 | propext, Classical.choice, Quot.sound |
| 599 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.hasUpperFrequencyBelow_of_finitary` | theorem | 5789 | propext, Classical.choice, Quot.sound |
| 600 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.not_isErgodicTypicalAt_of_finitary` | theorem | 5796 | propext, Classical.choice, Quot.sound |
| 601 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.FinitaryCarryObstruction` | def | 5805 | propext, Classical.choice, Quot.sound |
| 602 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.finitaryCarryObstruction` | theorem | 5809 | propext, Classical.choice, Quot.sound |
| 603 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.alternatingProgram` | def | 5814 | Nessuno |
| 604 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.trueCount_succ` | theorem | 5816 | propext, Classical.choice, Quot.sound |
| 605 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.trueCount_alternatingProgram` | theorem | 5822 | propext, Classical.choice, Quot.sound |
| 606 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.tendsto_nat_div_two` | theorem | 5842 | propext, Classical.choice, Quot.sound |
| 607 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.alternating_isErgodicTypical` | theorem | 5862 | propext, Classical.choice, Quot.sound |
| 608 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.alternating_not_isFinitaryProgram` | theorem | 5874 | propext, Classical.choice, Quot.sound |
| 609 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.exists_isErgodicTypical_not_isFinitaryProgram` | theorem | 5878 | propext, Classical.choice, Quot.sound |
| 610 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.PointwiseThresholdDescent` | def | 5885 | propext, Classical.choice, Quot.sound |
| 611 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.hasUpperFrequencyBelow_one_bitProgram` | theorem | 5890 | propext, Classical.choice, Quot.sound |
| 612 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.not_universal_carry_to_pointwiseThresholdDescent` | theorem | 5898 | propext, Classical.choice, Quot.sound |
| 613 | `Collatz2AdicFinitaryBridge.CollatzLevel4Finitary.carryObstruction_and_countermodel_to_universal_descent` | theorem | 5910 | propext, Classical.choice, Quot.sound |
| 614 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.acceleratedStep` | def | 5944 | Nessuno |
| 615 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.acceleratedOrbit` | def | 5948 | Nessuno |
| 616 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.oddBit` | def | 5951 | Nessuno |
| 617 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.oddCount` | def | 5954 | propext, Classical.choice, Quot.sound |
| 618 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.cesaroMean` | def | 5958 | propext, Classical.choice, Quot.sound |
| 619 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.thetaCrit` | def | 5962 | propext, Classical.choice, Quot.sound |
| 620 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.HasOddFrequencyLimSupBelow` | def | 5965 | propext, Classical.choice, Quot.sound |
| 621 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.DiophantineFinitePrefixRigidity` | structure | 5969 | propext, Classical.choice, Quot.sound |
| 622 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.LyapunovDescentHypothesis` | def | 5974 | propext, Classical.choice, Quot.sound |
| 623 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.BoundedOrbit` | def | 5979 | Nessuno |
| 624 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.EveryPositiveOrbitBounded` | def | 5983 | Nessuno |
| 625 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.ReachesOne` | def | 5987 | Nessuno |
| 626 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.PositivePeriodicPoint` | def | 5991 | Nessuno |
| 627 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.OnlyTrivialPositiveCycles` | def | 5995 | Nessuno |
| 628 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.iterate_pos` | theorem | 5999 | propext, Quot.sound |
| 629 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.exists_lt_iterate_eq_of_boundedOrbit` | theorem | 6008 | propext, Classical.choice, Quot.sound |
| 630 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.boundedOrbit_meets_positive_period` | theorem | 6017 | propext, Classical.choice, Quot.sound |
| 631 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.reachesOne_of_boundedOrbit` | theorem | 6027 | propext, Classical.choice, Quot.sound |
| 632 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.reachesOne_one` | theorem | 6042 | Nessuno |
| 633 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.boundedOrbit_of_period` | theorem | 6045 | propext, Classical.choice, Quot.sound |
| 634 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.boundedOrbit_of_reaches_bounded` | theorem | 6056 | propext, Classical.choice, Quot.sound |
| 635 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.acceleratedStep_pos` | theorem | 6072 | propext, Classical.choice, Quot.sound |
| 636 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.acceleratedStep_one` | theorem | 6078 | propext |
| 637 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.acceleratedStep_two` | theorem | 6081 | propext |
| 638 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.positivePeriodicPoint_one` | theorem | 6085 | propext, Classical.choice, Quot.sound |
| 639 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.positivePeriodicPoint_two` | theorem | 6090 | propext, Classical.choice, Quot.sound |
| 640 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.accelerated_one_bounded` | theorem | 6095 | propext, Classical.choice, Quot.sound |
| 641 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.boundedOrbit_of_reachesOne` | theorem | 6100 | propext, Classical.choice, Quot.sound |
| 642 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.boundedOrbit_of_descent` | theorem | 6106 | propext, Classical.choice, Quot.sound |
| 643 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.collatz_bounded_of_descent` | theorem | 6144 | propext, Classical.choice, Quot.sound |
| 644 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.strictDescent_of_rigidity_and_lyapunov` | theorem | 6152 | propext, Classical.choice, Quot.sound |
| 645 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.collatz_bounded_of_diophantine_rigidity_and_descent` | theorem | 6161 | propext, Classical.choice, Quot.sound |
| 646 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.NoDivergentOrbitHypothesis` | def | 6171 | Nessuno |
| 647 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.reachesOne_of_noDivergentOrbitHypothesis` | theorem | 6174 | propext, Classical.choice, Quot.sound |
| 648 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.noDivergent_iff_reachesOne` | theorem | 6184 | propext, Classical.choice, Quot.sound |
| 649 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.reachesOne_of_rigidity_and_lyapunov_and_cycles` | theorem | 6196 | propext, Classical.choice, Quot.sound |
| 650 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.Level4ToLevel5Hypotheses` | structure | 6206 | propext, Classical.choice, Quot.sound |
| 651 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.reachesOne_of_level4ToLevel5Hypotheses` | theorem | 6212 | propext, Classical.choice, Quot.sound |
| 652 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.zeroCollapseStep` | def | 6229 | Nessuno |
| 653 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.zeroCollapseStep_zero` | theorem | 6232 | propext |
| 654 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.zeroCollapseStep_two` | theorem | 6235 | propext |
| 655 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.zeroCollapseStep_three` | theorem | 6238 | propext |
| 656 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.zeroCollapseStep_iterate_zero` | theorem | 6242 | propext |
| 657 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.zeroCollapseStep_iterate_of_step_eq_zero` | theorem | 6248 | propext |
| 658 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.zeroCollapseStep_onlyTrivialPositiveCycles` | theorem | 6255 | propext, Quot.sound |
| 659 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.zeroCollapseStep_bounded_three` | theorem | 6270 | propext, Quot.sound |
| 660 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.zeroCollapseStep_not_reachesOne_three` | theorem | 6280 | propext |
| 661 | `Collatz2AdicFinitaryBridge.CollatzLevel4Closure.bounded_cycles_without_positivity_do_not_imply_reachesOne` | theorem | 6292 | propext, Quot.sound |
| 662 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.WeakFinitary` | def | 6314 | propext, Quot.sound |
| 663 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.level_zero_comparison_trivial` | theorem | 6318 | propext, Quot.sound |
| 664 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.weakFinitary_every` | theorem | 6328 | propext, Quot.sound |
| 665 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.zero_eq_twoPow_at_level` | theorem | 6332 | propext, Quot.sound |
| 666 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.zero_ne_twoPow_at_next_level` | theorem | 6337 | propext, Classical.choice, Quot.sound |
| 667 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.one_level_comparison_cannot_determine_next` | theorem | 6350 | propext, Classical.choice, Quot.sound |
| 668 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.allOddCorrectionZ` | def | 6357 | propext |
| 669 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.allOddCorrectionZ_zero` | theorem | 6361 | propext |
| 670 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.allOddCorrectionZ_succ` | theorem | 6363 | propext |
| 671 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.allOddCorrectionZ_two` | theorem | 6367 | propext |
| 672 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.oddCount_pos_does_not_force_lambda_pos` | theorem | 6372 | propext, Classical.choice, Quot.sound |
| 673 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.allOdd_rational_state_iff` | theorem | 6378 | propext, Classical.choice, Quot.sound |
| 674 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.allOdd_no_positive_rational_state` | theorem | 6385 | propext, Classical.choice, Quot.sound |
| 675 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.positive_lambda_rational_state_need_not_be_integral` | theorem | 6395 | propext, Classical.choice, Quot.sound |
| 676 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.BoundedOrbit` | def | 6406 | Nessuno |
| 677 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.ReachesOne` | def | 6410 | Nessuno |
| 678 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.OnlyTrivialPositiveCycles` | def | 6414 | Nessuno |
| 679 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.HasFiniteDescent` | def | 6419 | Nessuno |
| 680 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.successorDynamics` | def | 6423 | Nessuno |
| 681 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.iterate_successorDynamics` | theorem | 6425 | propext, Quot.sound |
| 682 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.successorDynamics_onlyTrivialPositiveCycles` | theorem | 6435 | propext, Classical.choice, Quot.sound |
| 683 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.successorDynamics_no_descent` | theorem | 6443 | propext, Quot.sound |
| 684 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.successorDynamics_two_unbounded` | theorem | 6450 | propext, Quot.sound |
| 685 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.successorDynamics_two_not_reachesOne` | theorem | 6458 | propext, Quot.sound |
| 686 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.cycle_exclusion_alone_is_insufficient` | theorem | 6466 | propext, Classical.choice, Quot.sound |
| 687 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.orbitOddReal` | def | 6479 | propext, Classical.choice, Quot.sound |
| 688 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.prefixAverage` | def | 6483 | propext, Classical.choice, Quot.sound |
| 689 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.tendsto_prefixAverage_of_periodic` | theorem | 6533 | propext, Classical.choice, Quot.sound |
| 690 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.successorOdd_periodic` | theorem | 6567 | propext, Classical.choice, Quot.sound |
| 691 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.successorOdd_sum_two` | theorem | 6576 | propext, Classical.choice, Quot.sound |
| 692 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.successorOdd_tendsto` | theorem | 6591 | propext, Classical.choice, Quot.sound |
| 693 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.successorOdd_limsup` | theorem | 6604 | propext, Classical.choice, Quot.sound |
| 694 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.thetaCrit` | def | 6609 | propext, Classical.choice, Quot.sound |
| 695 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.half_lt_thetaCrit` | theorem | 6612 | propext, Classical.choice, Quot.sound |
| 696 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.HasOddFrequencyLimSupBelow` | def | 6626 | propext, Classical.choice, Quot.sound |
| 697 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.successorDynamics_low_frequency` | theorem | 6630 | propext, Classical.choice, Quot.sound |
| 698 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.low_frequency_and_cycle_exclusion_do_not_imply_descent` | theorem | 6638 | propext, Classical.choice, Quot.sound |
| 699 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.collatzAcceleratedStep` | def | 6647 | Nessuno |
| 700 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.acceleratedParityBit` | def | 6651 | Nessuno |
| 701 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.binary_digits_are_not_accelerated_parityVector` | theorem | 6657 | propext, Classical.choice, Quot.sound |
| 702 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.BoxPointwise` | def | 6665 | Nessuno |
| 703 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.BoxAllNat` | def | 6668 | Nessuno |
| 704 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.positive_pointwise_not_all_nat` | theorem | 6673 | propext, Quot.sound |
| 705 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.dyadicBlock` | def | 6682 | propext, Classical.choice, Quot.sound |
| 706 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.BoxQuantDyadic` | def | 6685 | propext, Classical.choice, Quot.sound |
| 707 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.BoxAsDyadic` | def | 6690 | propext, Classical.choice, Quot.sound |
| 708 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.dyadicBlock_eq_image` | lemma | 6693 | propext, Classical.choice, Quot.sound |
| 709 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.card_dyadicBlock` | theorem | 6704 | propext, Classical.choice, Quot.sound |
| 710 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.one_le_of_mem_dyadicBlock` | lemma | 6711 | propext, Classical.choice, Quot.sound |
| 711 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.lower_le_of_mem_dyadicBlock` | lemma | 6716 | propext, Classical.choice, Quot.sound |
| 712 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.boxQuantDyadic_of_forall` | lemma | 6721 | propext, Classical.choice, Quot.sound |
| 713 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.boxAsDyadic_of_boxPointwise` | theorem | 6729 | propext, Classical.choice, Quot.sound |
| 714 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.ne_two_of_mem_dyadicBlock` | lemma | 6736 | propext, Classical.choice, Quot.sound |
| 715 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.boxAsDyadic_ne_two` | theorem | 6744 | propext, Classical.choice, Quot.sound |
| 716 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.not_boxPointwise_ne_two` | theorem | 6750 | propext, Quot.sound |
| 717 | `Collatz2AdicFinitaryBridge.CollatzLevel4Audit.not_universal_boxPointwise_transfer` | theorem | 6755 | propext, Classical.choice, Quot.sound |
| 718 | `Collatz2AdicFinitaryBridge.proj2Adic` | abbrev | 6766 | propext, Quot.sound |
| 719 | `Collatz2AdicFinitaryBridge.eulerLagariasResidue` | abbrev | 6770 | propext, Quot.sound |
| 720 | `Collatz2AdicFinitaryBridge.oddPrefixCount` | abbrev | 6774 | Nessuno |
| 721 | `Collatz2AdicFinitaryBridge.cycleCorrectionPrefix` | abbrev | 6778 | propext |
| 722 | `Collatz2AdicFinitaryBridge.Coherent2AdicInt` | abbrev | 6782 | propext, Quot.sound |
| 723 | `Collatz2AdicFinitaryBridge.natTo2Adic` | abbrev | 6785 | propext, Quot.sound |
| 724 | `Collatz2AdicFinitaryBridge.intTo2Adic` | def | 6788 | propext, Quot.sound |
| 725 | `Collatz2AdicFinitaryBridge.step2Adic` | abbrev | 6794 | propext, Classical.choice, Quot.sound |
| 726 | `Collatz2AdicFinitaryBridge.orbit2Adic` | abbrev | 6798 | propext, Classical.choice, Quot.sound |
| 727 | `Collatz2AdicFinitaryBridge.natTo2Adic_injective` | theorem | 6802 | propext, Quot.sound |
| 728 | `Collatz2AdicFinitaryBridge.natTo2Adic_step` | theorem | 6806 | propext, Classical.choice, Quot.sound |
| 729 | `Collatz2AdicFinitaryBridge.natTo2Adic_orbit` | theorem | 6812 | propext, Classical.choice, Quot.sound |
| 730 | `Collatz2AdicFinitaryBridge.eulerLagariasResidue_formula` | theorem | 6818 | propext, Classical.choice, Quot.sound |
| 731 | `Collatz2AdicFinitaryBridge.proj2Adic_eulerLagariasResidue` | theorem | 6826 | propext, Classical.choice, Quot.sound |
| 732 | `Collatz2AdicFinitaryBridge.parityState` | def | 6832 | propext, Classical.choice, Quot.sound |
| 733 | `Collatz2AdicFinitaryBridge.parityState_residue` | theorem | 6836 | propext, Classical.choice, Quot.sound |
| 734 | `Collatz2AdicFinitaryBridge.parityState_parityVector` | theorem | 6841 | propext, Classical.choice, Quot.sound |
| 735 | `Collatz2AdicFinitaryBridge.parityVector_shift` | theorem | 6849 | Quot.sound |
| 736 | `Collatz2AdicFinitaryBridge.parityState_shift_parityVector` | theorem | 6860 | propext, Classical.choice, Quot.sound |
| 737 | `Collatz2AdicFinitaryBridge.IsFinitaryProgram` | def | 6873 | propext, Quot.sound |
| 738 | `Collatz2AdicFinitaryBridge.IsPositiveFinitaryProgram` | def | 6877 | propext, Quot.sound |
| 739 | `Collatz2AdicFinitaryBridge.isFinitaryProgram_iff_exists_nat` | theorem | 6882 | propext, Classical.choice, Quot.sound |
| 740 | `Collatz2AdicFinitaryBridge.isPositiveFinitaryProgram_iff_exists_nat` | theorem | 6907 | propext, Classical.choice, Quot.sound |
| 741 | `Collatz2AdicFinitaryBridge.BoxFinitary` | def | 6924 | propext, Quot.sound |
| 742 | `Collatz2AdicFinitaryBridge.BoxPointwise` | def | 6928 | propext, Quot.sound |
| 743 | `Collatz2AdicFinitaryBridge.boxFinitary_iff_boxPointwise` | theorem | 6933 | propext, Classical.choice, Quot.sound |
| 744 | `Collatz2AdicFinitaryBridge.binaryBits` | def | 6940 | propext, Quot.sound |
| 745 | `Collatz2AdicFinitaryBridge.binaryBits_natTo2Adic` | theorem | 6944 | propext, Classical.choice, Quot.sound |
| 746 | `Collatz2AdicFinitaryBridge.binaryBits_natTo2Adic_stream` | theorem | 6950 | propext, Classical.choice, Quot.sound |
| 747 | `Collatz2AdicFinitaryBridge.parityFrequency` | def | 6956 | propext, Classical.choice, Quot.sound |
| 748 | `Collatz2AdicFinitaryBridge.parityFrequency_natTo2Adic` | theorem | 6959 | propext, Classical.choice, Quot.sound |
| 749 | `Collatz2AdicFinitaryBridge.IsErgodicTypical` | def | 6965 | propext, Classical.choice, Quot.sound |
| 750 | `Collatz2AdicFinitaryBridge.HighOddFrequency` | def | 6969 | propext, Classical.choice, Quot.sound |
| 751 | `Collatz2AdicFinitaryBridge.tendsto_parityFrequency_of_finitary` | theorem | 6973 | propext, Classical.choice, Quot.sound |
| 752 | `Collatz2AdicFinitaryBridge.not_isErgodicTypical_of_finitary` | theorem | 6983 | propext, Classical.choice, Quot.sound |
| 753 | `Collatz2AdicFinitaryBridge.liminf_parityFrequency_of_finitary` | theorem | 6991 | propext, Classical.choice, Quot.sound |
| 754 | `Collatz2AdicFinitaryBridge.thetaCrit_pos` | theorem | 6996 | propext, Classical.choice, Quot.sound |
| 755 | `Collatz2AdicFinitaryBridge.not_highOddFrequency_of_finitary` | theorem | 7001 | propext, Classical.choice, Quot.sound |
| 756 | `Collatz2AdicFinitaryBridge.NontrivialPeriodic` | def | 7007 | propext, Classical.choice, Quot.sound |
| 757 | `Collatz2AdicFinitaryBridge.nontrivialPeriodic_zero` | theorem | 7014 | propext, Classical.choice, Quot.sound |
| 758 | `Collatz2AdicFinitaryBridge.FinitaryCarryObstruction` | def | 7036 | propext, Classical.choice, Quot.sound |
| 759 | `Collatz2AdicFinitaryBridge.FinitaryCycleExclusion` | def | 7041 | propext, Classical.choice, Quot.sound |
| 760 | `Collatz2AdicFinitaryBridge.finitaryCarryObstruction_iff_cycleExclusion` | theorem | 7046 | propext, Classical.choice, Quot.sound |
| 761 | `Collatz2AdicFinitaryBridge.periodicLambda` | abbrev | 7055 | propext |
| 762 | `Collatz2AdicFinitaryBridge.periodicOddCount` | abbrev | 7058 | Nessuno |
| 763 | `Collatz2AdicFinitaryBridge.periodicCorrection` | abbrev | 7062 | propext |
| 764 | `Collatz2AdicFinitaryBridge.periodicResidue` | abbrev | 7066 | propext, Quot.sound |
| 765 | `Collatz2AdicFinitaryBridge.periodicState` | def | 7071 | propext, Classical.choice, Quot.sound |
| 766 | `Collatz2AdicFinitaryBridge.periodicState_residue` | theorem | 7076 | propext, Classical.choice, Quot.sound |
| 767 | `Collatz2AdicFinitaryBridge.lambda_mul_periodicState_residue` | theorem | 7081 | propext, Classical.choice, Quot.sound |
| 768 | `Collatz2AdicFinitaryBridge.zmodSMul` | def | 7088 | propext, Quot.sound |
| 769 | `Collatz2AdicFinitaryBridge.periodic_cycle_equation` | theorem | 7095 | propext, Classical.choice, Quot.sound |
| 770 | `Collatz2AdicFinitaryBridge.periodicState_eq_natTo2Adic_iff` | theorem | 7104 | propext, Classical.choice, Quot.sound |
| 771 | `Collatz2AdicFinitaryBridge.int_cast_wordResidue_of_affine_fixed` | theorem | 7118 | propext, Classical.choice, Quot.sound |
| 772 | `Collatz2AdicFinitaryBridge.affine_fixed_of_int_cast_wordResidue` | theorem | 7134 | propext, Classical.choice, Quot.sound |
| 773 | `Collatz2AdicFinitaryBridge.int_affine_fixed_iff_int_cast_wordResidue` | theorem | 7161 | propext, Classical.choice, Quot.sound |
| 774 | `Collatz2AdicFinitaryBridge.exists_nat_periodicState_iff_exists_nonneg_int_affine_fixed` | theorem | 7169 | propext, Classical.choice, Quot.sound |
| 775 | `Collatz2AdicFinitaryBridge.exists_pos_nat_periodicState_iff_lambda_dvd` | theorem | 7187 | propext, Classical.choice, Quot.sound |
| 776 | `Collatz2AdicFinitaryBridge.exists_pos_nat_periodicState_iff_exists_pos_nat_cycle_with_parity` | theorem | 7217 | propext, Classical.choice, Quot.sound |
| 777 | `Collatz2AdicFinitaryBridge.natAcceleratedStep_eq_closure` | theorem | 7229 | Nessuno |
| 778 | `Collatz2AdicFinitaryBridge.natAcceleratedOrbit_eq_closure` | theorem | 7234 | Nessuno |
| 779 | `Collatz2AdicFinitaryBridge.collatz_global_convergence_of_finitary_rigidity` | theorem | 7243 | propext, Classical.choice, Quot.sound |
| 780 | `Collatz2AdicFinitaryBridge.boxFinitary_reachesOne_of_finitary_rigidity` | theorem | 7276 | propext, Classical.choice, Quot.sound |
| 781 | `CollatzLevel5BitLength.bitLength` | abbrev | 7313 | propext, Quot.sound |
| 782 | `CollatzLevel5BitLength.acceleratedStep` | def | 7316 | Nessuno |
| 783 | `CollatzLevel5BitLength.two_mul_acceleratedStep_of_even` | theorem | 7320 | propext, Quot.sound |
| 784 | `CollatzLevel5BitLength.two_mul_acceleratedStep_of_odd` | theorem | 7329 | propext, Quot.sound |
| 785 | `CollatzLevel5BitLength.size_acceleratedStep_of_even` | theorem | 7339 | propext, Classical.choice, Quot.sound |
| 786 | `CollatzLevel5BitLength.lt_acceleratedStep_of_odd` | theorem | 7360 | propext, Quot.sound |
| 787 | `CollatzLevel5BitLength.size_acceleratedStep_bounds_of_odd_pos` | theorem | 7368 | propext, Classical.choice, Quot.sound |
| 788 | `CollatzLevel5BitLength.size_acceleratedStep_eq_or_eq_add_one_of_odd_pos` | theorem | 7385 | propext, Classical.choice, Quot.sound |
| 789 | `CollatzLevel5BitLength.size_acceleratedStep_eq_add_one_iff_of_odd_pos` | theorem | 7393 | propext, Classical.choice, Quot.sound |
| 790 | `CollatzLevel5BitLength.size_acceleratedStep_eq_iff_of_odd_pos` | theorem | 7413 | propext, Classical.choice, Quot.sound |
| 791 | `CollatzLevel5BitLength.size_acceleratedStep_cases_of_odd_pos` | theorem | 7434 | propext, Classical.choice, Quot.sound |
| 792 | `CollatzLevel5BitLength.test_zero` | theorem | 7449 | propext, Quot.sound |
| 793 | `CollatzLevel5BitLength.test_one` | theorem | 7453 | propext, Quot.sound |
| 794 | `CollatzLevel5BitLength.test_three` | theorem | 7458 | propext, Quot.sound |
| 795 | `CollatzLevel5BitLength.test_five` | theorem | 7463 | propext, Quot.sound |
| 796 | `CollatzLevel5BitLength.test_nine` | theorem | 7468 | propext, Quot.sound |
| 797 | `CollatzLevel5Bounded.acceleratedStep` | def | 7489 | Nessuno |
| 798 | `CollatzLevel5Bounded.acceleratedOrbit` | def | 7493 | Nessuno |
| 799 | `CollatzLevel5Bounded.acceleratedOrbit_zero` | theorem | 7495 | Nessuno |
| 800 | `CollatzLevel5Bounded.acceleratedStep_zero` | theorem | 7497 | propext |
| 801 | `CollatzLevel5Bounded.acceleratedOrbit_zero_start` | theorem | 7501 | propext |
| 802 | `CollatzLevel5Bounded.OrbitBounded` | def | 7505 | Nessuno |
| 803 | `CollatzLevel5Bounded.PowerBounded` | def | 7509 | propext |
| 804 | `CollatzLevel5Bounded.SizeBounded` | def | 7513 | propext, Quot.sound |
| 805 | `CollatzLevel5Bounded.FiniteBitSupport` | def | 7518 | propext |
| 806 | `CollatzLevel5Bounded.size_le_iff_lt_twoPow` | theorem | 7523 | propext, Classical.choice, Quot.sound |
| 807 | `CollatzLevel5Bounded.lt_twoPow_iff_testBit_window` | theorem | 7529 | propext, Quot.sound |
| 808 | `CollatzLevel5Bounded.size_le_iff_testBit_window` | theorem | 7539 | propext, Classical.choice, Quot.sound |
| 809 | `CollatzLevel5Bounded.powerBounded_iff_sizeBounded` | theorem | 7544 | propext, Classical.choice, Quot.sound |
| 810 | `CollatzLevel5Bounded.powerBounded_iff_finiteBitSupport` | theorem | 7553 | propext, Quot.sound |
| 811 | `CollatzLevel5Bounded.orbitBounded_iff_powerBounded` | theorem | 7562 | propext, Quot.sound |
| 812 | `CollatzLevel5Bounded.orbitBounded_iff_sizeBounded` | theorem | 7575 | propext, Classical.choice, Quot.sound |
| 813 | `CollatzLevel5Bounded.orbitBounded_iff_finiteBitSupport` | theorem | 7579 | propext, Quot.sound |
| 814 | `CollatzLevel5Bounded.sizeBounded_iff_finiteBitSupport` | theorem | 7583 | propext, Classical.choice, Quot.sound |
| 815 | `CollatzLevel5Bounded.zero_powerBounded` | theorem | 7588 | propext, Classical.choice, Quot.sound |
| 816 | `CollatzLevel5Bounded.zero_orbitBounded` | theorem | 7592 | propext, Classical.choice, Quot.sound |
| 817 | `CollatzLevel5Bounded.zero_sizeBounded` | theorem | 7595 | propext, Classical.choice, Quot.sound |
| 818 | `CollatzLevel5Bounded.zero_finiteBitSupport` | theorem | 7598 | propext, Classical.choice, Quot.sound |
| 819 | `CollatzLevel5Bounded.orbit_eq_zero_of_lt_twoPow_zero` | theorem | 7602 | propext, Classical.choice, Quot.sound |
| 820 | `CollatzLevel5Bounded.orbit_one_eq_zero_of_lt_twoPow_zero` | theorem | 7609 | propext, Classical.choice, Quot.sound |
| 821 | `CollatzLevel5Bounded.exists_fin_orbit_collision` | theorem | 7617 | propext, Classical.choice, Quot.sound |
| 822 | `CollatzLevel5Bounded.exists_lt_orbit_eq_of_powerBounded` | theorem | 7629 | propext, Classical.choice, Quot.sound |
| 823 | `CollatzLevel5Bounded.exists_positive_period_of_powerBounded` | theorem | 7643 | propext, Classical.choice, Quot.sound |
| 824 | `CollatzLevel5Bounded.exists_positive_period_of_orbitBounded` | theorem | 7656 | propext, Classical.choice, Quot.sound |
| 825 | `CollatzLevel5Bounded.zero_witness_of_positive_period_bound` | theorem | 7666 | propext, Classical.choice, Quot.sound |
| 826 | `CollatzLevel5Coherent.Coherent2AdicInt` | structure | 7684 | propext, Quot.sound |
| 827 | `CollatzLevel5Coherent.natTo2Adic` | def | 7690 | propext, Quot.sound |
| 828 | `CollatzLevel5Coherent.natTo2Adic_residue` | theorem | 7695 | propext, Quot.sound |
| 829 | `CollatzLevel5Coherent.StabilizesFrom` | def | 7699 | propext, Quot.sound |
| 830 | `CollatzLevel5Coherent.HighBitStabilization` | def | 7703 | propext, Quot.sound |
| 831 | `CollatzLevel5Coherent.IsFinitaryProgram` | abbrev | 7707 | propext, Quot.sound |
| 832 | `CollatzLevel5Coherent.acceleratedOrbit` | abbrev | 7710 | Nessuno |
| 833 | `CollatzLevel5Coherent.stabilizesFrom_natTo2Adic_iff_lt_twoPow` | theorem | 7715 | propext, Classical.choice, Quot.sound |
| 834 | `CollatzLevel5Coherent.isFinitaryProgram_natTo2Adic` | theorem | 7736 | propext, Classical.choice, Quot.sound |
| 835 | `CollatzLevel5Coherent.stabilizesFrom_natTo2Adic_iff_testBit_window` | theorem | 7742 | propext, Classical.choice, Quot.sound |
| 836 | `CollatzLevel5Coherent.OrbitHighBitStabilization` | def | 7749 | propext, Quot.sound |
| 837 | `CollatzLevel5Coherent.orbitBounded_iff_orbitHighBitStabilization` | theorem | 7753 | propext, Classical.choice, Quot.sound |
| 838 | `CollatzLevel5Coherent.orbitHighBitStabilization_iff_finiteBitSupport` | theorem | 7764 | propext, Classical.choice, Quot.sound |
| 839 | `CollatzLevel5Periodic.natResidue` | def | 7800 | propext |
| 840 | `CollatzLevel5Periodic.StableFrom` | def | 7803 | Nessuno |
| 841 | `CollatzLevel5Periodic.FinitaryStream` | def | 7807 | Nessuno |
| 842 | `CollatzLevel5Periodic.natResidue_eq_self_of_lt` | lemma | 7809 | propext |
| 843 | `CollatzLevel5Periodic.stableFrom_natResidue_iff` | theorem | 7815 | propext, Classical.choice, Quot.sound |
| 844 | `CollatzLevel5Periodic.StableFrom.mono` | theorem | 7836 | Nessuno |
| 845 | `CollatzLevel5Periodic.finitaryStream_natResidue` | theorem | 7843 | propext, Classical.choice, Quot.sound |
| 846 | `CollatzLevel5Periodic.stableFrom_natResidue_zero_iff` | theorem | 7847 | propext, Classical.choice, Quot.sound |
| 847 | `CollatzLevel5Periodic.stabilization_boundary_tests` | theorem | 7853 | propext, Classical.choice, Quot.sound |
| 848 | `CollatzLevel5Periodic.finitaryStream_natResidue_iff` | theorem | 7863 | propext, Classical.choice, Quot.sound |
| 849 | `CollatzLevel5Periodic.PositivePeriodicPoint` | def | 7872 | Nessuno |
| 850 | `CollatzLevel5Periodic.NontrivialPositivePeriodic` | def | 7876 | Nessuno |
| 851 | `CollatzLevel5Periodic.OnlyTrivialPositiveCycles` | def | 7880 | Nessuno |
| 852 | `CollatzLevel5Periodic.FinitaryNaturalCycleExclusion` | def | 7885 | propext |
| 853 | `CollatzLevel5Periodic.finitaryNaturalCycleExclusion_iff_onlyTrivialPositiveCycles` | theorem | 7892 | propext, Classical.choice, Quot.sound |
| 854 | `CollatzLevel5Periodic.finitaryStream_of_positivePeriodicPoint` | theorem | 7909 | propext, Classical.choice, Quot.sound |
| 855 | `CollatzLevel5Periodic.exists_uniform_stableFrom_of_fintype` | theorem | 7916 | propext, Classical.choice, Quot.sound |
| 856 | `CollatzLevel5Periodic.acceleratedStep` | def | 7925 | Nessuno |
| 857 | `CollatzLevel5Periodic.NontrivialPeriodicPoint` | def | 7931 | Nessuno |
| 858 | `CollatzLevel5Periodic.zero_nontrivialPeriodicPoint` | theorem | 7935 | propext, Quot.sound |
| 859 | `CollatzLevel5Periodic.accelerated_one_positivePeriodicPoint` | theorem | 7940 | propext, Classical.choice, Quot.sound |
| 860 | `CollatzLevel5Periodic.accelerated_two_positivePeriodicPoint` | theorem | 7946 | propext, Classical.choice, Quot.sound |
| 861 | `CollatzLevel5Periodic.accelerated_trivial_cycles_are_finitary` | theorem | 7953 | propext, Classical.choice, Quot.sound |
| 862 | `CollatzLevel5Periodic.periodicLambda` | def | 7960 | propext |
| 863 | `CollatzLevel5Periodic.periodicAffineMap` | def | 7965 | propext, Classical.choice, Quot.sound |
| 864 | `CollatzLevel5Periodic.periodicAffineMap_fixed_iff_cycleEquation` | theorem | 7970 | propext, Classical.choice, Quot.sound |
| 865 | `CollatzLevel5Periodic.PositiveNaturalCycleEquation` | def | 7988 | propext |
| 866 | `CollatzLevel5Periodic.PositiveNaturalAffineFixed` | def | 7992 | propext, Classical.choice, Quot.sound |
| 867 | `CollatzLevel5Periodic.positiveNaturalAffineFixed_iff_cycleEquation` | theorem | 7997 | propext, Classical.choice, Quot.sound |
| 868 | `CollatzLevel5Periodic.positiveNaturalCycleEquation_iff_lambda_dvd_and_correction_pos` | theorem | 8011 | propext, Classical.choice, Quot.sound |
| 869 | `CollatzLevel5Periodic.PositivePeriodicData` | structure | 8038 | Nessuno |
| 870 | `CollatzLevel5Periodic.positiveNaturalAffineFixed_iff_lambda_dvd` | theorem | 8047 | propext, Classical.choice, Quot.sound |
| 871 | `CollatzLevel5Periodic.positive_rational_affine_fixed_can_be_spurious` | theorem | 8056 | propext, Classical.choice, Quot.sound |
| 872 | `CollatzLevel5Periodic.negative_lambda_affine_fixed_is_not_positive` | theorem | 8069 | propext, Classical.choice, Quot.sound |
| 873 | `CollatzLevel5Periodic.PositiveCycleEquationData` | def | 8082 | propext |
| 874 | `CollatzLevel5Periodic.HeightFreeRank` | def | 8088 | propext |
| 875 | `CollatzLevel5Periodic.no_heightFreeRank` | theorem | 8095 | propext, Classical.choice, Quot.sound |
| 876 | `CollatzLevel5Periodic.stableFrom_of_height_bound` | theorem | 8112 | propext, Classical.choice, Quot.sound |
| 877 | `CollatzFrontierReduction.acceleratedStep` | def | 8140 | Nessuno |
| 878 | `CollatzFrontierReduction.acceleratedOrbit` | def | 8144 | Nessuno |
| 879 | `CollatzFrontierReduction.acceleratedOrbit_zero` | theorem | 8146 | Nessuno |
| 880 | `CollatzFrontierReduction.acceleratedOrbit_succ` | theorem | 8148 | propext, Quot.sound |
| 881 | `CollatzFrontierReduction.oddBit` | def | 8153 | Nessuno |
| 882 | `CollatzFrontierReduction.oddCount` | def | 8156 | propext, Classical.choice, Quot.sound |
| 883 | `CollatzFrontierReduction.cesaroMean` | def | 8160 | propext, Classical.choice, Quot.sound |
| 884 | `CollatzFrontierReduction.thetaCrit` | def | 8164 | propext, Classical.choice, Quot.sound |
| 885 | `CollatzFrontierReduction.HasOddFrequencyLimSupBelow` | def | 8167 | propext, Classical.choice, Quot.sound |
| 886 | `CollatzFrontierReduction.DiophantineFinitePrefixRigidity` | structure | 8171 | propext, Classical.choice, Quot.sound |
| 887 | `CollatzFrontierReduction.LyapunovDescentHypothesis` | def | 8176 | propext, Classical.choice, Quot.sound |
| 888 | `CollatzFrontierReduction.BoundedOrbit` | def | 8181 | Nessuno |
| 889 | `CollatzFrontierReduction.EveryPositiveOrbitBounded` | def | 8185 | Nessuno |
| 890 | `CollatzFrontierReduction.ReachesOne` | def | 8189 | Nessuno |
| 891 | `CollatzFrontierReduction.PositivePeriodicPoint` | def | 8193 | Nessuno |
| 892 | `CollatzFrontierReduction.OnlyTrivialPositiveCycles` | def | 8197 | Nessuno |
| 893 | `CollatzFrontierReduction.StrictDescent` | def | 8201 | Nessuno |
| 894 | `CollatzFrontierReduction.iterate_pos` | theorem | 8205 | propext, Quot.sound |
| 895 | `CollatzFrontierReduction.exists_lt_iterate_eq_of_boundedOrbit` | theorem | 8214 | propext, Classical.choice, Quot.sound |
| 896 | `CollatzFrontierReduction.boundedOrbit_meets_positive_period` | theorem | 8223 | propext, Classical.choice, Quot.sound |
| 897 | `CollatzFrontierReduction.reachesOne_of_boundedOrbit` | theorem | 8233 | propext, Classical.choice, Quot.sound |
| 898 | `CollatzFrontierReduction.boundedOrbit_of_period` | theorem | 8247 | propext, Classical.choice, Quot.sound |
| 899 | `CollatzFrontierReduction.boundedOrbit_of_reaches_bounded` | theorem | 8258 | propext, Classical.choice, Quot.sound |
| 900 | `CollatzFrontierReduction.acceleratedStep_pos` | theorem | 8274 | propext, Classical.choice, Quot.sound |
| 901 | `CollatzFrontierReduction.acceleratedStep_zero` | theorem | 8280 | propext |
| 902 | `CollatzFrontierReduction.acceleratedStep_one` | theorem | 8283 | propext |
| 903 | `CollatzFrontierReduction.acceleratedStep_two` | theorem | 8286 | propext |
| 904 | `CollatzFrontierReduction.acceleratedOrbit_pos` | theorem | 8290 | propext, Classical.choice, Quot.sound |
| 905 | `CollatzFrontierReduction.acceleratedOrbit_zero_start` | theorem | 8295 | propext |
| 906 | `CollatzFrontierReduction.positivePeriodicPoint_one` | theorem | 8299 | propext, Classical.choice, Quot.sound |
| 907 | `CollatzFrontierReduction.positivePeriodicPoint_two` | theorem | 8304 | propext, Classical.choice, Quot.sound |
| 908 | `CollatzFrontierReduction.accelerated_one_bounded` | theorem | 8309 | propext, Classical.choice, Quot.sound |
| 909 | `CollatzFrontierReduction.boundedOrbit_of_reachesOne` | theorem | 8314 | propext, Classical.choice, Quot.sound |
| 910 | `CollatzFrontierReduction.boundedOrbit_of_strictDescent` | theorem | 8320 | propext, Classical.choice, Quot.sound |
| 911 | `CollatzFrontierReduction.collatz_bounded_of_strictDescent` | theorem | 8344 | propext, Classical.choice, Quot.sound |
| 912 | `CollatzFrontierReduction.strictDescent_of_rigidity_and_lyapunov` | theorem | 8351 | propext, Classical.choice, Quot.sound |
| 913 | `CollatzFrontierReduction.collatz_bounded_of_diophantine_rigidity_and_descent` | theorem | 8359 | propext, Classical.choice, Quot.sound |
| 914 | `CollatzFrontierReduction.reachesOne_of_bounded_positive_orbits` | theorem | 8367 | propext, Classical.choice, Quot.sound |
| 915 | `CollatzFrontierReduction.Level6` | structure | 8382 | propext, Classical.choice, Quot.sound |
| 916 | `CollatzFrontierReduction.Level7` | def | 8392 | Nessuno |
| 917 | `CollatzFrontierReduction.level6_bounded` | theorem | 8396 | propext, Classical.choice, Quot.sound |
| 918 | `CollatzFrontierReduction.everyPositiveBounded_iff_level7` | theorem | 8402 | propext, Classical.choice, Quot.sound |
| 919 | `CollatzFrontierReduction.level6_implies_level7` | theorem | 8412 | propext, Classical.choice, Quot.sound |
| 920 | `CollatzFrontierReduction.level7_of_rigidity_and_lyapunov_and_cycles` | theorem | 8417 | propext, Classical.choice, Quot.sound |
| 921 | `CollatzFrontierReduction.reachesOne_one` | theorem | 8424 | Nessuno |
| 922 | `CollatzFrontierReduction.reachesOne_two` | theorem | 8427 | propext |
| 923 | `CollatzFrontierReduction.zero_never_reachesOne` | theorem | 8431 | propext |
| 924 | `CollatzFrontierReduction.oddCountOn` | def | 8451 | propext, Classical.choice, Quot.sound |
| 925 | `CollatzFrontierReduction.cesaroMeanOn` | def | 8455 | propext, Classical.choice, Quot.sound |
| 926 | `CollatzFrontierReduction.HasOddFrequencyLimSupBelowOn` | def | 8458 | propext, Classical.choice, Quot.sound |
| 927 | `CollatzFrontierReduction.HasPositiveTimeDescent` | def | 8461 | Nessuno |
| 928 | `CollatzFrontierReduction.NontrivialPositivePeriodicPoint` | def | 8464 | Nessuno |
| 929 | `CollatzFrontierReduction.onlyTrivialPositiveCycles_iff_no_nontrivial` | theorem | 8467 | Nessuno |
| 930 | `CollatzFrontierReduction.RefinedFinitaryCarryObstruction` | structure | 8486 | propext, Classical.choice, Quot.sound |
| 931 | `CollatzFrontierReduction.refinedCarry_iff_rigidity_and_cycles` | theorem | 8491 | propext, Classical.choice, Quot.sound |
| 932 | `CollatzFrontierReduction.refinedCarry_rigidity_projection` | theorem | 8501 | propext, Classical.choice, Quot.sound |
| 933 | `CollatzFrontierReduction.refinedCarry_cycle_projection` | theorem | 8506 | propext, Classical.choice, Quot.sound |
| 934 | `CollatzFrontierReduction.refinedCarry_of_rigidity_and_cycles` | theorem | 8512 | propext, Classical.choice, Quot.sound |
| 935 | `CollatzFrontierReduction.refinedCarry_iff_rigidity_and_no_nontrivial_cycles` | theorem | 8520 | propext, Classical.choice, Quot.sound |
| 936 | `CollatzFrontierReduction.RefinedCarryLyapunovInput` | structure | 8529 | propext, Classical.choice, Quot.sound |
| 937 | `CollatzFrontierReduction.refinedCarry_and_lyapunov_iff_input` | theorem | 8534 | propext, Classical.choice, Quot.sound |
| 938 | `CollatzFrontierReduction.RefinedCarryDescentBridge` | def | 8544 | propext, Classical.choice, Quot.sound |
| 939 | `CollatzFrontierReduction.RefinedFinitaryCarryObstructionOn` | def | 8548 | propext, Classical.choice, Quot.sound |
| 940 | `CollatzFrontierReduction.LyapunovDescentHypothesisOn` | def | 8553 | propext, Classical.choice, Quot.sound |
| 941 | `CollatzFrontierReduction.refinedCarryOn_accelerated_iff` | theorem | 8558 | propext, Classical.choice, Quot.sound |
| 942 | `CollatzFrontierReduction.lyapunovOn_accelerated_iff` | theorem | 8568 | propext, Classical.choice, Quot.sound |
| 943 | `CollatzFrontierReduction.refinedCarryLyapunovInput_iff_level6` | theorem | 8574 | propext, Classical.choice, Quot.sound |
| 944 | `CollatzFrontierReduction.strictDescent_of_refinedCarry_and_lyapunov` | theorem | 8585 | propext, Classical.choice, Quot.sound |
| 945 | `CollatzFrontierReduction.collatz_bounded_of_refinedCarry_and_lyapunov` | theorem | 8594 | propext, Classical.choice, Quot.sound |
| 946 | `CollatzFrontierReduction.reachesOne_of_refinedCarry_and_lyapunov` | theorem | 8602 | propext, Classical.choice, Quot.sound |
| 947 | `CollatzFrontierReduction.reachesOne_of_refinedCarryLyapunovInput` | theorem | 8611 | propext, Classical.choice, Quot.sound |
| 948 | `CollatzFrontierReduction.reachesOne_of_refinedCarry_and_descentBridge` | theorem | 8617 | propext, Classical.choice, Quot.sound |
| 949 | `CollatzFrontierReduction.reachesOne_iff_bounded_of_refinedCarry` | theorem | 8624 | propext, Classical.choice, Quot.sound |
| 950 | `CollatzFrontierReduction.accelerated_orbit_one_eq_one_or_two` | theorem | 8636 | propext, Quot.sound |
| 951 | `CollatzFrontierReduction.lyapunov_of_reachesOne` | theorem | 8650 | propext, Classical.choice, Quot.sound |
| 952 | `CollatzFrontierReduction.onlyTrivialPositiveCycles_of_reachesOne` | theorem | 8669 | propext, Quot.sound |
| 953 | `CollatzFrontierReduction.reachesOne_iff_bounded_and_cycles` | theorem | 8700 | propext, Classical.choice, Quot.sound |
| 954 | `CollatzFrontierReduction.zero_is_nontrivial_periodic_without_positivity` | theorem | 8716 | propext, Classical.choice, Quot.sound |
| 955 | `CollatzFrontierReduction.skipTwoDynamics` | def | 8721 | Nessuno |
| 956 | `CollatzFrontierReduction.iterate_skipTwoDynamics` | theorem | 8723 | propext, Quot.sound |
| 957 | `CollatzFrontierReduction.skipTwoDynamics_parity` | theorem | 8733 | propext, Quot.sound |
| 958 | `CollatzFrontierReduction.skipTwoDynamics_onlyTrivialPositiveCycles` | theorem | 8739 | propext, Quot.sound |
| 959 | `CollatzFrontierReduction.skipTwoDynamics_no_descent` | theorem | 8747 | propext, Quot.sound |
| 960 | `CollatzFrontierReduction.skipTwoDynamics_oddCount_two` | theorem | 8753 | propext, Classical.choice, Quot.sound |
| 961 | `CollatzFrontierReduction.skipTwoDynamics_cesaroMean_two` | theorem | 8758 | propext, Classical.choice, Quot.sound |
| 962 | `CollatzFrontierReduction.skipTwoDynamics_limsup_two` | theorem | 8763 | propext, Classical.choice, Quot.sound |
| 963 | `CollatzFrontierReduction.thetaCrit_pos` | theorem | 8771 | propext, Classical.choice, Quot.sound |
| 964 | `CollatzFrontierReduction.skipTwoDynamics_low_frequency_two` | theorem | 8775 | propext, Classical.choice, Quot.sound |
| 965 | `CollatzFrontierReduction.low_frequency_and_cycle_exclusion_do_not_imply_descent` | theorem | 8782 | propext, Classical.choice, Quot.sound |
| 966 | `CollatzFrontierReduction.doubleShiftDynamics` | def | 8800 | Nessuno |
| 967 | `CollatzFrontierReduction.le_iterate_doubleShiftDynamics` | theorem | 8803 | propext, Quot.sound |
| 968 | `CollatzFrontierReduction.doubleShiftDynamics_onlyTrivialPositiveCycles` | theorem | 8813 | propext, Quot.sound |
| 969 | `CollatzFrontierReduction.doubleShiftDynamics_no_descent` | theorem | 8822 | propext, Quot.sound |
| 970 | `CollatzFrontierReduction.doubleShiftDynamics_iterate_even` | theorem | 8829 | propext, Quot.sound |
| 971 | `CollatzFrontierReduction.doubleShiftDynamics_oddCount_of_pos` | theorem | 8836 | propext, Classical.choice, Quot.sound |
| 972 | `CollatzFrontierReduction.doubleShiftDynamics_cesaroMean_of_pos` | theorem | 8862 | propext, Classical.choice, Quot.sound |
| 973 | `CollatzFrontierReduction.doubleShiftDynamics_tendsto_zero` | theorem | 8870 | propext, Classical.choice, Quot.sound |
| 974 | `CollatzFrontierReduction.doubleShiftDynamics_limsup_zero` | theorem | 8882 | propext, Classical.choice, Quot.sound |
| 975 | `CollatzFrontierReduction.doubleShiftDynamics_refinedCarry` | theorem | 8888 | propext, Classical.choice, Quot.sound |
| 976 | `CollatzFrontierReduction.doubleShiftDynamics_not_lyapunov` | theorem | 8896 | propext, Classical.choice, Quot.sound |
| 977 | `CollatzFrontierReduction.refinedCarry_does_not_supply_lyapunov_in_general` | theorem | 8906 | propext, Classical.choice, Quot.sound |
| 978 | `CollatzFrontierReduction.thetaCrit_lt_one` | theorem | 8922 | propext, Classical.choice, Quot.sound |
| 979 | `CollatzFrontierReduction.skipTwoDynamics_oddCount_one` | theorem | 8927 | propext, Classical.choice, Quot.sound |
| 980 | `CollatzFrontierReduction.skipTwoDynamics_cesaroMean_one_of_pos` | theorem | 8933 | propext, Classical.choice, Quot.sound |
| 981 | `CollatzFrontierReduction.skipTwoDynamics_tendsto_one` | theorem | 8941 | propext, Classical.choice, Quot.sound |
| 982 | `CollatzFrontierReduction.skipTwoDynamics_limsup_one` | theorem | 8948 | propext, Classical.choice, Quot.sound |
| 983 | `CollatzFrontierReduction.skipTwoDynamics_not_low_frequency_one` | theorem | 8953 | propext, Classical.choice, Quot.sound |
| 984 | `CollatzFrontierReduction.binaryCount` | def | 8959 | propext, Classical.choice, Quot.sound |
| 985 | `CollatzFrontierReduction.binaryCesaroMean` | def | 8963 | propext, Classical.choice, Quot.sound |
| 986 | `CollatzFrontierReduction.HasBinaryFrequencyLimSupBelow` | def | 8967 | propext, Classical.choice, Quot.sound |
| 987 | `CollatzFrontierReduction.binaryCount_one` | theorem | 8972 | propext, Classical.choice, Quot.sound |
| 988 | `CollatzFrontierReduction.binaryCesaroMean_one_of_pos` | theorem | 8985 | propext, Classical.choice, Quot.sound |
| 989 | `CollatzFrontierReduction.binaryCesaroMean_one_tendsto` | theorem | 8992 | propext, Classical.choice, Quot.sound |
| 990 | `CollatzFrontierReduction.binaryCesaroMean_one_limsup` | theorem | 8999 | propext, Classical.choice, Quot.sound |
| 991 | `CollatzFrontierReduction.binary_one_low_frequency` | theorem | 9004 | propext, Classical.choice, Quot.sound |
| 992 | `CollatzFrontierReduction.binary_low_does_not_give_accelerated_low` | theorem | 9010 | propext, Classical.choice, Quot.sound |
| 993 | `CollatzFrontierCountermodels.alternating` | def | 9044 | propext, Classical.choice, Quot.sound |
| 994 | `CollatzFrontierCountermodels.alternating_nonneg` | lemma | 9046 | propext, Classical.choice, Quot.sound |
| 995 | `CollatzFrontierCountermodels.alternating_le_one` | lemma | 9050 | propext, Classical.choice, Quot.sound |
| 996 | `CollatzFrontierCountermodels.frequently_alternating_eq_one` | lemma | 9054 | propext, Classical.choice, Quot.sound |
| 997 | `CollatzFrontierCountermodels.frequently_alternating_eq_zero` | lemma | 9060 | propext, Classical.choice, Quot.sound |
| 998 | `CollatzFrontierCountermodels.liminf_alternating` | theorem | 9067 | propext, Classical.choice, Quot.sound |
| 999 | `CollatzFrontierCountermodels.limsup_alternating` | theorem | 9077 | propext, Classical.choice, Quot.sound |
| 1000 | `CollatzFrontierCountermodels.thetaCrit` | def | 9087 | propext, Classical.choice, Quot.sound |
| 1001 | `CollatzFrontierCountermodels.thetaCrit_pos` | theorem | 9089 | propext, Classical.choice, Quot.sound |
| 1002 | `CollatzFrontierCountermodels.thetaCrit_lt_one` | theorem | 9092 | propext, Classical.choice, Quot.sound |
| 1003 | `CollatzFrontierCountermodels.low_liminf_does_not_imply_low_limsup` | theorem | 9098 | propext, Classical.choice, Quot.sound |
| 1004 | `CollatzFrontierCountermodels.prefixAverage` | def | 9105 | propext, Classical.choice, Quot.sound |
| 1005 | `CollatzFrontierCountermodels.tendsto_prefixAverage_of_periodic` | theorem | 9155 | propext, Classical.choice, Quot.sound |
| 1006 | `CollatzFrontierCountermodels.alternating_periodic` | theorem | 9189 | propext, Classical.choice, Quot.sound |
| 1007 | `CollatzFrontierCountermodels.alternating_sum_two` | theorem | 9196 | propext, Classical.choice, Quot.sound |
| 1008 | `CollatzFrontierCountermodels.alternating_tendsto_prefixAverage` | theorem | 9202 | propext, Classical.choice, Quot.sound |
| 1009 | `CollatzFrontierCountermodels.orbitOddReal` | def | 9212 | propext, Classical.choice, Quot.sound |
| 1010 | `CollatzFrontierCountermodels.HasOddFrequencyLimSupBelow` | def | 9216 | propext, Classical.choice, Quot.sound |
| 1011 | `CollatzFrontierCountermodels.HasFiniteDescent` | def | 9220 | Nessuno |
| 1012 | `CollatzFrontierCountermodels.OnlyTrivialPositiveCycles` | def | 9224 | Nessuno |
| 1013 | `CollatzFrontierCountermodels.successorDynamics` | def | 9228 | Nessuno |
| 1014 | `CollatzFrontierCountermodels.iterate_successorDynamics` | theorem | 9230 | propext, Quot.sound |
| 1015 | `CollatzFrontierCountermodels.successorOdd_periodic` | theorem | 9239 | propext, Classical.choice, Quot.sound |
| 1016 | `CollatzFrontierCountermodels.successorOdd_sum_two` | theorem | 9248 | propext, Classical.choice, Quot.sound |
| 1017 | `CollatzFrontierCountermodels.successorOdd_tendsto` | theorem | 9263 | propext, Classical.choice, Quot.sound |
| 1018 | `CollatzFrontierCountermodels.successorOdd_limsup` | theorem | 9275 | propext, Classical.choice, Quot.sound |
| 1019 | `CollatzFrontierCountermodels.half_lt_thetaCrit` | theorem | 9280 | propext, Classical.choice, Quot.sound |
| 1020 | `CollatzFrontierCountermodels.successorDynamics_low_frequency` | theorem | 9294 | propext, Classical.choice, Quot.sound |
| 1021 | `CollatzFrontierCountermodels.successorDynamics_no_descent` | theorem | 9300 | propext, Quot.sound |
| 1022 | `CollatzFrontierCountermodels.successorDynamics_onlyTrivialPositiveCycles` | theorem | 9307 | propext, Classical.choice, Quot.sound |
| 1023 | `CollatzFrontierCountermodels.low_frequency_and_cycle_exclusion_do_not_imply_descent` | theorem | 9316 | propext, Classical.choice, Quot.sound |
| 1024 | `CollatzFrontierCountermodels.acceleratedStep` | def | 9324 | Nessuno |
| 1025 | `CollatzFrontierCountermodels.acceleratedOrbit` | def | 9328 | Nessuno |
| 1026 | `CollatzFrontierCountermodels.acceleratedOrbit_succ` | lemma | 9330 | propext, Quot.sound |
| 1027 | `CollatzFrontierCountermodels.acceleratedStep_one` | theorem | 9334 | propext |
| 1028 | `CollatzFrontierCountermodels.acceleratedStep_two` | theorem | 9337 | propext |
| 1029 | `CollatzFrontierCountermodels.acceleratedOrbit_one` | theorem | 9341 | propext, Quot.sound |
| 1030 | `CollatzFrontierCountermodels.accelerated_one_orbitOddReal` | theorem | 9355 | propext, Classical.choice, Quot.sound |
| 1031 | `CollatzFrontierCountermodels.accelerated_one_parity_tendsto` | theorem | 9364 | propext, Classical.choice, Quot.sound |
| 1032 | `CollatzFrontierCountermodels.binaryReal` | def | 9371 | propext, Classical.choice, Quot.sound |
| 1033 | `CollatzFrontierCountermodels.binaryReal_one` | theorem | 9375 | propext, Classical.choice, Quot.sound |
| 1034 | `CollatzFrontierCountermodels.sum_binaryReal_one` | theorem | 9385 | propext, Classical.choice, Quot.sound |
| 1035 | `CollatzFrontierCountermodels.binary_one_tendsto_prefixAverage` | theorem | 9397 | propext, Classical.choice, Quot.sound |
| 1036 | `CollatzFrontierCountermodels.accelerated_parity_frequency_ne_binary_frequency` | theorem | 9407 | propext, Classical.choice, Quot.sound |
| 1037 | `CollatzFrontierAudit.acceleratedStep` | def | 9438 | Nessuno |
| 1038 | `CollatzFrontierAudit.acceleratedOrbit` | def | 9442 | Nessuno |
| 1039 | `CollatzFrontierAudit.size_step_zero` | theorem | 9447 | propext, Quot.sound |
| 1040 | `CollatzFrontierAudit.size_step_one_boundary` | theorem | 9451 | propext, Quot.sound |
| 1041 | `CollatzFrontierAudit.overflow_threshold_must_be_nonstrict` | theorem | 9457 | propext, Quot.sound |
| 1042 | `CollatzFrontierAudit.requested_size_tests` | theorem | 9463 | propext, Quot.sound |
| 1043 | `CollatzFrontierAudit.size_power_two_not_le_exponent` | theorem | 9471 | propext, Quot.sound |
| 1044 | `CollatzFrontierAudit.power_two_has_bit_at_exponent` | theorem | 9476 | propext, Quot.sound |
| 1045 | `CollatzFrontierAudit.one_shows_L_sub_one_window_is_too_short` | theorem | 9480 | propext, Quot.sound |
| 1046 | `CollatzFrontierAudit.odd_size_ne_zero` | theorem | 9485 | propext, Classical.choice, Quot.sound |
| 1047 | `CollatzFrontierAudit.zero_testBit_window` | theorem | 9492 | propext, Quot.sound |
| 1048 | `CollatzFrontierAudit.cappedSucc` | def | 9498 | Nessuno |
| 1049 | `CollatzFrontierAudit.cappedSucc_le` | theorem | 9500 | propext, Quot.sound |
| 1050 | `CollatzFrontierAudit.cappedSucc_iterate_le` | theorem | 9504 | propext, Quot.sound |
| 1051 | `CollatzFrontierAudit.cappedSucc_iterate_of_le` | theorem | 9512 | propext, Quot.sound |
| 1052 | `CollatzFrontierAudit.weak_power_bound_has_no_forced_prefix_repeat` | theorem | 9524 | propext, Quot.sound |
| 1053 | `CollatzFrontierAudit.accelerated_zero_has_positive_period` | theorem | 9539 | propext, Classical.choice, Quot.sound |
| 1054 | `CollatzFrontierAudit.AllPeriodicPointsTrivial` | def | 9544 | Nessuno |
| 1055 | `CollatzFrontierAudit.all_natural_cycle_exclusion_is_false` | theorem | 9548 | propext, Classical.choice, Quot.sound |
| 1056 | `CollatzFrontierAudit.AffineMembership` | def | 9556 | propext |
| 1057 | `CollatzFrontierAudit.PositiveAffineMembership` | def | 9560 | propext |
| 1058 | `CollatzFrontierAudit.affine_membership_has_arbitrary_height` | theorem | 9567 | propext, Classical.choice, Quot.sound |
| 1059 | `CollatzFrontierAudit.no_uniform_rank_from_affine_membership` | theorem | 9574 | propext, Classical.choice, Quot.sound |
| 1060 | `CollatzFrontierAudit.OnlyTrivialPositiveCycles` | def | 9583 | Nessuno |
| 1061 | `CollatzFrontierAudit.LegacyCarryShape` | def | 9588 | Nessuno |
| 1062 | `CollatzFrontierAudit.oddCount` | def | 9592 | propext, Classical.choice, Quot.sound |
| 1063 | `CollatzFrontierAudit.cesaroMean` | def | 9596 | propext, Classical.choice, Quot.sound |
| 1064 | `CollatzFrontierAudit.thetaCrit` | def | 9600 | propext, Classical.choice, Quot.sound |
| 1065 | `CollatzFrontierAudit.thetaCrit_pos` | theorem | 9602 | propext, Classical.choice, Quot.sound |
| 1066 | `CollatzFrontierAudit.BinaryProgram` | abbrev | 9606 | Nessuno |
| 1067 | `CollatzFrontierAudit.binaryProgram` | def | 9608 | propext |
| 1068 | `CollatzFrontierAudit.BinaryFinitary` | def | 9610 | Nessuno |
| 1069 | `CollatzFrontierAudit.binaryTrueCount` | def | 9613 | propext, Classical.choice, Quot.sound |
| 1070 | `CollatzFrontierAudit.binaryFrequency` | def | 9616 | propext, Classical.choice, Quot.sound |
| 1071 | `CollatzFrontierAudit.HighBinaryFrequency` | def | 9620 | propext, Classical.choice, Quot.sound |
| 1072 | `CollatzFrontierAudit.binaryProgram_finitary` | theorem | 9623 | propext, Classical.choice, Quot.sound |
| 1073 | `CollatzFrontierAudit.binaryTrueCount_eq_of_tail_false` | theorem | 9628 | propext, Classical.choice, Quot.sound |
| 1074 | `CollatzFrontierAudit.binaryTrueCount_eventually_constant` | theorem | 9638 | propext, Classical.choice, Quot.sound |
| 1075 | `CollatzFrontierAudit.binaryFrequency_eventually_eq` | theorem | 9646 | propext, Classical.choice, Quot.sound |
| 1076 | `CollatzFrontierAudit.tendsto_binaryFrequency_of_finitary` | theorem | 9654 | propext, Classical.choice, Quot.sound |
| 1077 | `CollatzFrontierAudit.not_highBinaryFrequency` | theorem | 9661 | propext, Classical.choice, Quot.sound |
| 1078 | `CollatzFrontierAudit.LegacyNaturalCarry` | def | 9667 | propext, Classical.choice, Quot.sound |
| 1079 | `CollatzFrontierAudit.HasOddFrequencyLimSupBelow` | def | 9671 | propext, Classical.choice, Quot.sound |
| 1080 | `CollatzFrontierAudit.AcceleratedRigidity` | def | 9675 | propext, Classical.choice, Quot.sound |
| 1081 | `CollatzFrontierAudit.oddStep` | def | 9679 | Nessuno |
| 1082 | `CollatzFrontierAudit.le_iterate_of_lt_step` | theorem | 9681 | propext, Quot.sound |
| 1083 | `CollatzFrontierAudit.no_positive_period_of_lt_step` | theorem | 9690 | propext, Quot.sound |
| 1084 | `CollatzFrontierAudit.oddStep_onlyTrivialPositiveCycles` | theorem | 9697 | propext, Quot.sound |
| 1085 | `CollatzFrontierAudit.oddStep_legacyNaturalCarry` | theorem | 9705 | propext, Classical.choice, Quot.sound |
| 1086 | `CollatzFrontierAudit.oddStep_preserves_odd` | theorem | 9708 | propext, Quot.sound |
| 1087 | `CollatzFrontierAudit.oddStep_iterate_odd` | theorem | 9712 | propext, Quot.sound |
| 1088 | `CollatzFrontierAudit.oddStep_oddCount` | theorem | 9720 | propext, Classical.choice, Quot.sound |
| 1089 | `CollatzFrontierAudit.oddStep_cesaroMean` | theorem | 9725 | propext, Classical.choice, Quot.sound |
| 1090 | `CollatzFrontierAudit.oddStep_cesaroMean_tendsto` | theorem | 9732 | propext, Classical.choice, Quot.sound |
| 1091 | `CollatzFrontierAudit.oddStep_limsup` | theorem | 9739 | propext, Classical.choice, Quot.sound |
| 1092 | `CollatzFrontierAudit.thetaCrit_lt_one` | theorem | 9743 | propext, Classical.choice, Quot.sound |
| 1093 | `CollatzFrontierAudit.oddStep_not_acceleratedRigidity` | theorem | 9748 | propext, Classical.choice, Quot.sound |
| 1094 | `CollatzFrontierAudit.legacy_natural_carry_does_not_imply_accelerated_rigidity` | theorem | 9757 | propext, Classical.choice, Quot.sound |
| 1095 | `CollatzFrontierAudit.RefinedNaturalCarry` | def | 9763 | propext, Classical.choice, Quot.sound |
| 1096 | `CollatzFrontierAudit.rigidity_of_refinedNaturalCarry` | theorem | 9766 | propext, Classical.choice, Quot.sound |
| 1097 | `CollatzFrontierReduction.bitLength` | abbrev | 9773 | propext, Quot.sound |
| 1098 | `CollatzFrontierReduction.OrbitBounded` | abbrev | 9779 | Nessuno |
| 1099 | `CollatzFrontierReduction.PowerBounded` | abbrev | 9782 | propext |
| 1100 | `CollatzFrontierReduction.SizeBounded` | abbrev | 9785 | propext, Quot.sound |
| 1101 | `CollatzFrontierReduction.FiniteBitSupport` | abbrev | 9788 | propext |
| 1102 | `CollatzFrontierReduction.acceleratedStep_eq_bitLength_component` | theorem | 9791 | Nessuno |
| 1103 | `CollatzFrontierReduction.bitLength_acceleratedStep_of_even` | theorem | 9795 | propext, Classical.choice, Quot.sound |
| 1104 | `CollatzFrontierReduction.bitLength_acceleratedStep_eq_or_eq_add_one_of_odd_pos` | theorem | 9800 | propext, Classical.choice, Quot.sound |
| 1105 | `CollatzFrontierReduction.bitLength_acceleratedStep_eq_add_one_iff_of_odd_pos` | theorem | 9807 | propext, Classical.choice, Quot.sound |
| 1106 | `CollatzFrontierReduction.bitLength_acceleratedStep_eq_iff_of_odd_pos` | theorem | 9814 | propext, Classical.choice, Quot.sound |
| 1107 | `CollatzFrontierReduction.orbitBounded_iff_powerBounded` | theorem | 9821 | propext, Quot.sound |
| 1108 | `CollatzFrontierReduction.orbitBounded_iff_sizeBounded` | theorem | 9825 | propext, Classical.choice, Quot.sound |
| 1109 | `CollatzFrontierReduction.orbitBounded_iff_finiteBitSupport` | theorem | 9829 | propext, Quot.sound |
| 1110 | `CollatzFrontierReduction.exists_positive_period_of_powerBounded` | theorem | 9834 | propext, Classical.choice, Quot.sound |
| 1111 | `CollatzFrontierReduction.exists_positive_period_of_orbitBounded` | theorem | 9841 | propext, Classical.choice, Quot.sound |
| 1112 | `CollatzFrontierReduction.Coherent2AdicInt` | abbrev | 9847 | propext, Quot.sound |
| 1113 | `CollatzFrontierReduction.natTo2Adic` | abbrev | 9850 | propext, Quot.sound |
| 1114 | `CollatzFrontierReduction.StabilizesFrom` | abbrev | 9853 | propext, Quot.sound |
| 1115 | `CollatzFrontierReduction.OrbitHighBitStabilization` | abbrev | 9857 | propext, Quot.sound |
| 1116 | `CollatzFrontierReduction.stabilizesFrom_natTo2Adic_iff_lt_twoPow` | theorem | 9861 | propext, Classical.choice, Quot.sound |
| 1117 | `CollatzFrontierReduction.orbitBounded_iff_orbitHighBitStabilization` | theorem | 9866 | propext, Classical.choice, Quot.sound |
| 1118 | `CollatzFrontierReduction.isFinitaryProgram_natTo2Adic` | theorem | 9872 | propext, Classical.choice, Quot.sound |
| 1119 | `CollatzFrontierReduction.orbitBounded_iff_boundedOrbit` | theorem | 9877 | Nessuno |
| 1120 | `CollatzFrontierReduction.PeriodicFinitaryObstruction` | abbrev | 9881 | propext |
| 1121 | `CollatzFrontierReduction.periodicFinitaryObstruction_iff_onlyTrivialPositiveCycles` | theorem | 9885 | propext, Classical.choice, Quot.sound |
| 1122 | `CollatzFrontierReduction.AperiodicHighTailObstruction` | abbrev | 9891 | propext, Classical.choice, Quot.sound |
| 1123 | `CollatzFrontierReduction.refinedCarry_iff_periodic_and_aperiodic` | theorem | 9895 | propext, Classical.choice, Quot.sound |
| 1124 | `CollatzFrontierReduction.Level6_PenultimateCarryAndBakerBridge` | abbrev | 9908 | propext, Classical.choice, Quot.sound |
| 1125 | `CollatzFrontierReduction.Level7_CompleteCollatzConjecture` | abbrev | 9911 | Nessuno |
| 1126 | `CollatzDiophantineRigidity.acceleratedStep` | def | 9926 | Nessuno |
| 1127 | `CollatzDiophantineRigidity.acceleratedOrbit` | def | 9930 | Nessuno |
| 1128 | `CollatzDiophantineRigidity.acceleratedOrbit_zero` | theorem | 9932 | Nessuno |
| 1129 | `CollatzDiophantineRigidity.acceleratedOrbit_succ` | theorem | 9934 | propext, Quot.sound |
| 1130 | `CollatzDiophantineRigidity.cycleOdds` | def | 9939 | Nessuno |
| 1131 | `CollatzDiophantineRigidity.cycleCorrectionZ` | def | 9945 | propext |
| 1132 | `CollatzDiophantineRigidity.cycleCorrectionZ_zero` | theorem | 9951 | propext |
| 1133 | `CollatzDiophantineRigidity.cycleCorrectionZ_succ_of_even` | theorem | 9953 | propext |
| 1134 | `CollatzDiophantineRigidity.cycleCorrectionZ_succ_of_odd` | theorem | 9958 | propext |
| 1135 | `CollatzDiophantineRigidity.cycleOdds_zero` | theorem | 9963 | Nessuno |
| 1136 | `CollatzDiophantineRigidity.cycleOdds_succ_of_even` | theorem | 9965 | propext |
| 1137 | `CollatzDiophantineRigidity.cycleOdds_succ_of_odd` | theorem | 9970 | propext |
| 1138 | `CollatzDiophantineRigidity.two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ` | theorem | 9976 | propext, Quot.sound |
| 1139 | `CollatzDiophantineRigidity.cycleCorrection` | def | 10024 | propext |
| 1140 | `CollatzDiophantineRigidity.cycleCorrection_zero` | theorem | 10030 | propext |
| 1141 | `CollatzDiophantineRigidity.cycleCorrection_succ_of_even` | theorem | 10032 | propext |
| 1142 | `CollatzDiophantineRigidity.cycleCorrection_succ_of_odd` | theorem | 10037 | propext |
| 1143 | `CollatzDiophantineRigidity.natCast_cycleCorrection` | theorem | 10042 | propext |
| 1144 | `CollatzDiophantineRigidity.cycleCorrectionZ_nonneg` | theorem | 10052 | propext |
| 1145 | `CollatzDiophantineRigidity.cycleOdds_le` | theorem | 10057 | propext |
| 1146 | `CollatzDiophantineRigidity.acceleratedStep_pos` | theorem | 10068 | propext, Quot.sound |
| 1147 | `CollatzDiophantineRigidity.acceleratedOrbit_pos` | theorem | 10073 | propext, Quot.sound |
| 1148 | `CollatzDiophantineRigidity.cycleCorrectionZ_eq_zero_of_cycleOdds_eq_zero` | theorem | 10082 | propext, Quot.sound |
| 1149 | `CollatzDiophantineRigidity.cycleCorrection_eq_zero_of_cycleOdds_eq_zero` | theorem | 10095 | propext, Quot.sound |
| 1150 | `CollatzDiophantineRigidity.cycle_eq_addZ` | theorem | 10102 | propext, Quot.sound |
| 1151 | `CollatzDiophantineRigidity.cycle_eq_subZ` | theorem | 10108 | propext, Classical.choice, Quot.sound |
| 1152 | `CollatzDiophantineRigidity.cycle_eq_add` | theorem | 10114 | propext, Quot.sound |
| 1153 | `CollatzDiophantineRigidity.cycle_eq_sub` | theorem | 10123 | propext, Quot.sound |
| 1154 | `CollatzDiophantineRigidity.cycle_eq_add_real` | theorem | 10130 | propext, Classical.choice, Quot.sound |
| 1155 | `CollatzDiophantineRigidity.cycle_eq_sub_real` | theorem | 10136 | propext, Classical.choice, Quot.sound |
| 1156 | `CollatzDiophantineRigidity.three_pow_le_two_pow_of_cycle` | theorem | 10143 | propext, Classical.choice, Quot.sound |
| 1157 | `CollatzDiophantineRigidity.cycleCorrection_pos_iff_gap_pos` | theorem | 10156 | propext, Classical.choice, Quot.sound |
| 1158 | `CollatzDiophantineRigidity.cycle_exp_ratio` | theorem | 10181 | propext, Classical.choice, Quot.sound |
| 1159 | `CollatzDiophantineRigidity.cycle_log_gap` | theorem | 10193 | propext, Classical.choice, Quot.sound |
| 1160 | `CollatzDiophantineRigidity.cycleOdds_pos_of_cycle` | theorem | 10210 | propext, Classical.choice, Quot.sound |
| 1161 | `CollatzDiophantineRigidity.zero_time_closed_and_cycleOdds_zero` | theorem | 10225 | Nessuno |
| 1162 | `CollatzDiophantineRigidity.zero_orbit_closed_and_cycleOdds_zero` | theorem | 10229 | propext, Quot.sound |
| 1163 | `CollatzDiophantineRigidity.acceleratedStep_castZ_of_even` | theorem | 10241 | propext |
| 1164 | `CollatzDiophantineRigidity.acceleratedStep_castZ_of_odd` | theorem | 10247 | propext |
| 1165 | `CollatzDiophantineRigidity.two_mul_acceleratedStep_castZ_of_even` | theorem | 10254 | propext |
| 1166 | `CollatzDiophantineRigidity.two_mul_acceleratedStep_castZ_of_odd` | theorem | 10262 | propext, Quot.sound |
| 1167 | `CollatzDiophantineRigidity.trivial_cycle_one_odd_step_at_zero` | theorem | 10270 | propext |
| 1168 | `CollatzDiophantineRigidity.trivial_cycle_two_odd_step_at_one` | theorem | 10276 | propext, Classical.choice, Quot.sound |
| 1169 | `CollatzDiophantineRigidity.trivial_cycle_from_one` | theorem | 10282 | propext, Classical.choice, Quot.sound |
| 1170 | `CollatzDiophantineRigidity.trivial_cycle_from_two` | theorem | 10287 | propext, Classical.choice, Quot.sound |
| 1171 | `CollatzDiophantineRigidity.oddCount` | def | 10291 | Nessuno |
| 1172 | `CollatzDiophantineRigidity.cycleCorrection_pos_of_cycleOdds_pos` | theorem | 10295 | propext, Classical.choice, Quot.sound |
| 1173 | `CollatzDiophantineRigidity.cycleCorrection_le` | theorem | 10308 | propext, Classical.choice, Quot.sound |
| 1174 | `CollatzDiophantineRigidity.exists_correction_eq_two_pow_of_cycleOdds_eq_one` | theorem | 10337 | propext, Quot.sound |
| 1175 | `CollatzDiophantineRigidity.single_odd_cycle_classify` | theorem | 10356 | propext, Quot.sound |
| 1176 | `CollatzDiophantineRigidity.single_odd_cycle_values` | theorem | 10366 | propext, Classical.choice, Quot.sound |
| 1177 | `CollatzDiophantineRigidity.single_odd_cycle_eq_one_of_odd` | theorem | 10414 | propext, Classical.choice, Quot.sound |
| 1178 | `CollatzDiophantineRigidity.diophantineLambda` | def | 10423 | propext |
| 1179 | `CollatzDiophantineRigidity.diophantineLambda_pos` | theorem | 10426 | propext, Classical.choice, Quot.sound |
| 1180 | `CollatzDiophantineRigidity.cycle_le_correction_ratio` | theorem | 10438 | propext, Classical.choice, Quot.sound |
| 1181 | `CollatzDiophantineRigidity.cycleCorrection_scaled_bound` | theorem | 10460 | propext, Classical.choice, Quot.sound |
| 1182 | `CollatzDiophantineRigidity.cycleCorrection_bound` | theorem | 10490 | propext, Classical.choice, Quot.sound |
| 1183 | `CollatzDiophantineRigidity.cycle_le_sharp_correction_ratio` | theorem | 10508 | propext, Classical.choice, Quot.sound |
| 1184 | `CollatzLevel6Integration.logTwoOverLogThree` | def | 10546 | propext, Classical.choice, Quot.sound |
| 1185 | `CollatzLevel6Integration.cycleLogGap` | def | 10549 | propext, Classical.choice, Quot.sound |
| 1186 | `CollatzLevel6Integration.rationalSlope` | def | 10553 | propext, Classical.choice, Quot.sound |
| 1187 | `CollatzLevel6Integration.ratCast_rationalSlope` | theorem | 10555 | propext, Classical.choice, Quot.sound |
| 1188 | `CollatzLevel6Integration.rationalSlope_den_dvd` | theorem | 10560 | propext, Classical.choice, Quot.sound |
| 1189 | `CollatzLevel6Integration.rationalSlope_den_le` | theorem | 10566 | propext, Classical.choice, Quot.sound |
| 1190 | `CollatzLevel6Integration.rationalSlope_den_eq_of_coprime` | theorem | 10571 | propext, Classical.choice, Quot.sound |
| 1191 | `CollatzLevel6Integration.logThree_pos` | theorem | 10579 | propext, Classical.choice, Quot.sound |
| 1192 | `CollatzLevel6Integration.logThree_ne_zero` | theorem | 10581 | propext, Classical.choice, Quot.sound |
| 1193 | `CollatzLevel6Integration.cycleLogGap_eq_log_div` | theorem | 10584 | propext, Classical.choice, Quot.sound |
| 1194 | `CollatzLevel6Integration.logRatio_sub_slope` | theorem | 10590 | propext, Classical.choice, Quot.sound |
| 1195 | `CollatzLevel6Integration.cycleLogGap_pos_of_power_lt` | theorem | 10600 | propext, Classical.choice, Quot.sound |
| 1196 | `CollatzLevel6Integration.slope_lt_logRatio_of_power_lt` | theorem | 10608 | propext, Classical.choice, Quot.sound |
| 1197 | `CollatzLevel6Integration.cycleLogGap_bounds_int` | theorem | 10619 | propext, Classical.choice, Quot.sound |
| 1198 | `CollatzLevel6Integration.cycle_slope_lt_logRatio_int` | theorem | 10661 | propext, Classical.choice, Quot.sound |
| 1199 | `CollatzLevel6Integration.cycle_abs_logRatio_sub_slope_int` | theorem | 10673 | propext, Classical.choice, Quot.sound |
| 1200 | `CollatzLevel6Integration.cycle_logRatio_error_int` | theorem | 10684 | propext, Classical.choice, Quot.sound |
| 1201 | `CollatzLevel6Integration.logRatio_error_lt_legendre_of_threshold` | theorem | 10703 | propext, Classical.choice, Quot.sound |
| 1202 | `CollatzLevel6Integration.cycle_legendre_error_int` | theorem | 10722 | propext, Classical.choice, Quot.sound |
| 1203 | `CollatzLevel6Integration.cycle_logRatio_error_lt_one_of_correction_le` | theorem | 10734 | propext, Classical.choice, Quot.sound |
| 1204 | `CollatzLevel6Integration.cycle_legendre_error_of_correction_le` | theorem | 10752 | propext, Classical.choice, Quot.sound |
| 1205 | `CollatzLevel6Integration.logRatio_legendre_error_reduced_denominator` | theorem | 10769 | propext, Classical.choice, Quot.sound |
| 1206 | `CollatzLevel6Integration.cycle_exists_convs_int` | theorem | 10789 | propext, Classical.choice, Quot.sound |
| 1207 | `CollatzLevel6Integration.cycle_exists_convs_of_correction_le` | theorem | 10801 | propext, Classical.choice, Quot.sound |
| 1208 | `CollatzLevel6.logRatio` | def | 10826 | propext, Classical.choice, Quot.sound |
| 1209 | `CollatzLevel6.CFPrefix` | inductive | 10831 | propext, Classical.choice, Quot.sound |
| 1210 | `CollatzLevel6.cfValue` | def | 10837 | propext, Classical.choice, Quot.sound |
| 1211 | `CollatzLevel6.CFPrefix.head_floor` | theorem | 10843 | propext, Classical.choice, Quot.sound |
| 1212 | `CollatzLevel6.CFPrefix.tail` | theorem | 10848 | propext, Classical.choice, Quot.sound |
| 1213 | `CollatzLevel6.CFPrefix.take` | theorem | 10853 | propext, Classical.choice, Quot.sound |
| 1214 | `CollatzLevel6.convergent_eq_cfValue` | theorem | 10865 | propext, Classical.choice, Quot.sound |
| 1215 | `CollatzLevel6.PositiveTail` | def | 10881 | Nessuno |
| 1216 | `CollatzLevel6.cfPrefix_of_between` | theorem | 10887 | propext, Classical.choice, Quot.sound |
| 1217 | `CollatzLevel6.logPrefix` | def | 10936 | Nessuno |
| 1218 | `CollatzLevel6.cfPrefix_lower` | theorem | 10939 | propext, Classical.choice, Quot.sound |
| 1219 | `CollatzLevel6.cfPrefix_upper` | theorem | 10955 | propext, Classical.choice, Quot.sound |
| 1220 | `CollatzLevel6.logRatio_gt_of_threePow_lt_twoPow` | theorem | 10971 | propext, Classical.choice, Quot.sound |
| 1221 | `CollatzLevel6.logRatio_lt_of_twoPow_lt_threePow` | theorem | 10983 | propext, Classical.choice, Quot.sound |
| 1222 | `CollatzLevel6.logRatio_lower_bracket` | theorem | 10994 | propext, Classical.choice, Quot.sound |
| 1223 | `CollatzLevel6.logRatio_upper_bracket` | theorem | 10998 | propext, Classical.choice, Quot.sound |
| 1224 | `CollatzLevel6.cfPrefix_logRatio` | theorem | 11003 | propext, Classical.choice, Quot.sound |
| 1225 | `CollatzLevel6.convs_eq_cfValue` | theorem | 11010 | propext, Classical.choice, Quot.sound |
| 1226 | `CollatzLevel6.convs_logRatio_0` | theorem | 11016 | propext, Classical.choice, Quot.sound |
| 1227 | `CollatzLevel6.convs_logRatio_1` | theorem | 11021 | propext, Classical.choice, Quot.sound |
| 1228 | `CollatzLevel6.convs_logRatio_2` | theorem | 11026 | propext, Classical.choice, Quot.sound |
| 1229 | `CollatzLevel6.convs_logRatio_3` | theorem | 11031 | propext, Classical.choice, Quot.sound |
| 1230 | `CollatzLevel6.convs_logRatio_4` | theorem | 11036 | propext, Classical.choice, Quot.sound |
| 1231 | `CollatzLevel6.convs_logRatio_5` | theorem | 11041 | propext, Classical.choice, Quot.sound |
| 1232 | `CollatzLevel6.convs_logRatio_6` | theorem | 11046 | propext, Classical.choice, Quot.sound |
| 1233 | `CollatzLevel6.convs_logRatio_7` | theorem | 11051 | propext, Classical.choice, Quot.sound |
| 1234 | `CollatzLevel6.convs_logRatio_8` | theorem | 11056 | propext, Classical.choice, Quot.sound |
| 1235 | `CollatzLevel6.convs_logRatio_9` | theorem | 11061 | propext, Classical.choice, Quot.sound |
| 1236 | `CollatzLevel6.convs_logRatio_10` | theorem | 11066 | propext, Classical.choice, Quot.sound |
| 1237 | `CollatzLevel6.den_natCast_div_dvd` | theorem | 11073 | propext, Classical.choice, Quot.sound |
| 1238 | `CollatzLevel6.exists_convs_eq_natCast_div` | theorem | 11080 | propext, Classical.choice, Quot.sound |
| 1239 | `CollatzLevel6.logRatio_sub_natCast_div` | theorem | 11102 | propext, Classical.choice, Quot.sound |
| 1240 | `CollatzLevel6.exists_convs_of_log_gap_of_scale` | theorem | 11114 | propext, Classical.choice, Quot.sound |
| 1241 | `CollatzLevel6.exists_convs_of_log_gap_of_correction_le` | theorem | 11146 | propext, Classical.choice, Quot.sound |
| 1242 | `CollatzLevel6LiteratureAudit.legendre_of_exact_hypothesis` | theorem | 11175 | propext, Classical.choice, Quot.sound |
| 1243 | `CollatzLevel6LiteratureAudit.auditStep` | def | 11181 | Nessuno |
| 1244 | `CollatzLevel6LiteratureAudit.auditOrbit` | def | 11185 | Nessuno |
| 1245 | `CollatzLevel6LiteratureAudit.auditOdds` | def | 11188 | Nessuno |
| 1246 | `CollatzLevel6LiteratureAudit.auditCorrection` | def | 11193 | propext |
| 1247 | `CollatzLevel6LiteratureAudit.auditOrbit_succ` | theorem | 11199 | propext, Quot.sound |
| 1248 | `CollatzLevel6LiteratureAudit.fourfold_trivial_cycle_data` | theorem | 11204 | propext, Classical.choice, Quot.sound |
| 1249 | `CollatzLevel6LiteratureAudit.one_le_fourfold_trivial_prefix` | theorem | 11209 | propext, Classical.choice, Quot.sound |
| 1250 | `CollatzLevel6LiteratureAudit.fourfold_trivial_gap_gt_one` | theorem | 11215 | propext, Classical.choice, Quot.sound |
| 1251 | `CollatzLevel6LiteratureAudit.fourfold_trivial_scaled_error_gt_unit` | theorem | 11221 | propext, Classical.choice, Quot.sound |
| 1252 | `CollatzLevel6LiteratureAudit.fourfold_trivial_integer_equation` | theorem | 11235 | propext |
| 1253 | `CollatzLevel6LiteratureAudit.fourfold_trivial_correction_bound` | theorem | 11240 | propext, Classical.choice, Quot.sound |
| 1254 | `CollatzLevel6Correction.oddCount` | def | 11261 | Nessuno |
| 1255 | `CollatzLevel6Correction.correction` | def | 11266 | propext |
| 1256 | `CollatzLevel6Correction.oddCount_zero` | theorem | 11270 | Nessuno |
| 1257 | `CollatzLevel6Correction.correction_zero` | theorem | 11272 | propext |
| 1258 | `CollatzLevel6Correction.oddCount_succ` | theorem | 11274 | Nessuno |
| 1259 | `CollatzLevel6Correction.correction_succ` | theorem | 11277 | propext |
| 1260 | `CollatzLevel6Correction.oddCount_succ_of_odd` | theorem | 11281 | propext |
| 1261 | `CollatzLevel6Correction.oddCount_succ_of_even` | theorem | 11285 | propext |
| 1262 | `CollatzLevel6Correction.correction_succ_of_odd` | theorem | 11289 | propext |
| 1263 | `CollatzLevel6Correction.correction_succ_of_even` | theorem | 11293 | propext |
| 1264 | `CollatzLevel6Correction.oddCount_le_length` | theorem | 11297 | propext, Quot.sound |
| 1265 | `CollatzLevel6Correction.oddCount_eq_zero_of_all_even` | theorem | 11304 | propext |
| 1266 | `CollatzLevel6Correction.correction_eq_zero_of_all_even` | theorem | 11314 | propext |
| 1267 | `CollatzLevel6Correction.OddSuffix` | def | 11325 | Nessuno |
| 1268 | `CollatzLevel6Correction.all_even_of_oddCount_eq_zero` | theorem | 11328 | propext, Quot.sound |
| 1269 | `CollatzLevel6Correction.correction_pos_of_oddCount_pos` | theorem | 11344 | propext, Classical.choice, Quot.sound |
| 1270 | `CollatzLevel6Correction.oddSuffix_succ_of_odd` | theorem | 11357 | Nessuno |
| 1271 | `CollatzLevel6Correction.oddSuffix_succ_of_even` | theorem | 11367 | propext, Quot.sound |
| 1272 | `CollatzLevel6Correction.suffixFrom` | def | 11383 | Nessuno |
| 1273 | `CollatzLevel6Correction.suffixFrom_apply` | theorem | 11385 | Nessuno |
| 1274 | `CollatzLevel6Correction.oddCount_suffixFrom_self` | theorem | 11387 | propext |
| 1275 | `CollatzLevel6Correction.correction_suffixFrom_self` | theorem | 11392 | propext |
| 1276 | `CollatzLevel6Correction.suffixFrom_eval` | theorem | 11398 | propext, Classical.choice, Quot.sound |
| 1277 | `CollatzLevel6Correction.correction_scaled_bound` | theorem | 11423 | propext, Classical.choice, Quot.sound |
| 1278 | `CollatzLevel6Correction.correction_bound` | theorem | 11453 | propext, Classical.choice, Quot.sound |
| 1279 | `CollatzLevel6Correction.correction_scaled_bound_eq_iff_oddSuffix` | theorem | 11471 | propext, Classical.choice, Quot.sound |
| 1280 | `CollatzLevel6Correction.correction_bound_eq_iff_oddSuffix` | theorem | 11536 | propext, Classical.choice, Quot.sound |
| 1281 | `CollatzLevel6Correction.correction_bound_attained` | theorem | 11561 | propext, Classical.choice, Quot.sound |
| 1282 | `CollatzLevel6Correction.correction_scaled_bound_attained` | theorem | 11570 | propext, Classical.choice, Quot.sound |
| 1283 | `CollatzLevel6Correction.correction_20_gt_three_pow_oddCount` | theorem | 11579 | propext, Classical.choice, Quot.sound |
| 1284 | `CollatzLevel6Correction.closed_eq_sharp_ratio_of_bound` | theorem | 11588 | propext, Classical.choice, Quot.sound |
| 1285 | `CollatzLevel6Correction.closed_eq_sharp_mul_of_bound` | theorem | 11611 | propext, Classical.choice, Quot.sound |
| 1286 | `CollatzDiophantineRigidity.cycle_le_sharp_correction_ratio_sub_two_pow` | theorem | 11632 | propext, Classical.choice, Quot.sound |
| 1287 | `CollatzDiophantineRigidity.cycle_add_two_pow_div_gap_le_original_ratio` | theorem | 11654 | propext, Classical.choice, Quot.sound |
| 1288 | `CollatzDiophantineRigidity.cycle_mul_gap_add_two_pow_le_sharp` | theorem | 11669 | propext, Classical.choice, Quot.sound |
| 1289 | `CollatzDiophantineRigidity.actual_prefix_correction_bound_attained` | theorem | 11681 | propext, Classical.choice, Quot.sound |
| 1290 | `CollatzLevel6BitBalance.acceleratedStep` | def | 11705 | Nessuno |
| 1291 | `CollatzLevel6BitBalance.acceleratedOrbit` | def | 11709 | Nessuno |
| 1292 | `CollatzLevel6BitBalance.acceleratedOrbit_zero` | theorem | 11711 | Nessuno |
| 1293 | `CollatzLevel6BitBalance.acceleratedOrbit_succ` | theorem | 11713 | propext, Quot.sound |
| 1294 | `CollatzLevel6BitBalance.cycleOdds` | def | 11718 | Nessuno |
| 1295 | `CollatzLevel6BitBalance.cycleOdds_zero` | theorem | 11722 | Nessuno |
| 1296 | `CollatzLevel6BitBalance.IsOddNonoverflow` | def | 11725 | propext, Quot.sound |
| 1297 | `CollatzLevel6BitBalance.isOddNonoverflowDecidable` | instance | 11728 | propext, Quot.sound |
| 1298 | `CollatzLevel6BitBalance.oddNonoverflows` | def | 11733 | propext, Quot.sound |
| 1299 | `CollatzLevel6BitBalance.oddNonoverflows_zero` | theorem | 11737 | propext, Quot.sound |
| 1300 | `CollatzLevel6BitBalance.AllOddOverflow` | def | 11740 | propext, Quot.sound |
| 1301 | `CollatzLevel6BitBalance.NoOddOverflow` | def | 11745 | propext, Quot.sound |
| 1302 | `CollatzLevel6BitBalance.acceleratedStep_pos` | theorem | 11751 | propext, Quot.sound |
| 1303 | `CollatzLevel6BitBalance.acceleratedOrbit_pos` | theorem | 11755 | propext, Quot.sound |
| 1304 | `CollatzLevel6BitBalance.two_mul_acceleratedStep_of_even` | theorem | 11763 | propext, Quot.sound |
| 1305 | `CollatzLevel6BitBalance.two_mul_acceleratedStep_of_odd` | theorem | 11771 | propext, Quot.sound |
| 1306 | `CollatzLevel6BitBalance.size_acceleratedStep_add_one_of_even_pos` | theorem | 11780 | propext, Classical.choice, Quot.sound |
| 1307 | `CollatzLevel6BitBalance.lt_acceleratedStep_of_odd` | theorem | 11797 | propext, Quot.sound |
| 1308 | `CollatzLevel6BitBalance.size_acceleratedStep_bounds_of_odd_pos` | theorem | 11803 | propext, Classical.choice, Quot.sound |
| 1309 | `CollatzLevel6BitBalance.size_acceleratedStep_of_odd_overflow` | theorem | 11820 | propext, Classical.choice, Quot.sound |
| 1310 | `CollatzLevel6BitBalance.size_acceleratedStep_of_odd_nonoverflow` | theorem | 11833 | propext, Classical.choice, Quot.sound |
| 1311 | `CollatzLevel6BitBalance.cycleOdds_succ_of_even` | theorem | 11847 | propext |
| 1312 | `CollatzLevel6BitBalance.cycleOdds_succ_of_odd` | theorem | 11852 | propext |
| 1313 | `CollatzLevel6BitBalance.oddNonoverflows_succ_of_even` | theorem | 11857 | propext, Quot.sound |
| 1314 | `CollatzLevel6BitBalance.oddNonoverflows_succ_of_overflow` | theorem | 11865 | propext, Quot.sound |
| 1315 | `CollatzLevel6BitBalance.oddNonoverflows_succ_of_nonoverflow` | theorem | 11875 | propext, Quot.sound |
| 1316 | `CollatzLevel6BitBalance.size_orbit_balance` | theorem | 11888 | propext, Classical.choice, Quot.sound |
| 1317 | `CollatzLevel6BitBalance.size_orbit_add_k_le` | theorem | 11915 | propext, Classical.choice, Quot.sound |
| 1318 | `CollatzLevel6BitBalance.oddNonoverflows_eq_zero_iff_allOddOverflow` | theorem | 11921 | propext, Quot.sound |
| 1319 | `CollatzLevel6BitBalance.size_orbit_add_k_eq_iff_allOddOverflow` | theorem | 11958 | propext, Classical.choice, Quot.sound |
| 1320 | `CollatzLevel6BitBalance.size_orbit_add_k_eq_of_allOddOverflow` | theorem | 11966 | propext, Classical.choice, Quot.sound |
| 1321 | `CollatzLevel6BitBalance.oddNonoverflows_eq_cycleOdds_of_noOddOverflow` | theorem | 11973 | propext, Quot.sound |
| 1322 | `CollatzLevel6BitBalance.size_orbit_add_k_eq_of_noOddOverflow` | theorem | 11992 | propext, Classical.choice, Quot.sound |
| 1323 | `CollatzLevel6BitBalance.test_zero_time` | theorem | 12001 | propext, Quot.sound |
| 1324 | `CollatzLevel6BitBalance.test_zero_counterexample` | theorem | 12011 | propext, Quot.sound |
| 1325 | `CollatzLevel6BitBalance.test_one_allOddOverflow` | theorem | 12017 | propext, Quot.sound |
| 1326 | `CollatzLevel6BitBalance.test_nine_noOddOverflow` | theorem | 12028 | propext, Quot.sound |
| 1327 | `CollatzLevel6BitBalance.test_nine_two_steps` | theorem | 12039 | propext, Quot.sound |
| 1328 | `CollatzLevel78Architecture.acceleratedStep` | def | 12077 | Nessuno |
| 1329 | `CollatzLevel78Architecture.acceleratedOrbit` | def | 12081 | Nessuno |
| 1330 | `CollatzLevel78Architecture.acceleratedOrbit_zero` | theorem | 12083 | Nessuno |
| 1331 | `CollatzLevel78Architecture.acceleratedOrbit_succ` | theorem | 12085 | propext, Quot.sound |
| 1332 | `CollatzLevel78Architecture.oddBit` | def | 12090 | Nessuno |
| 1333 | `CollatzLevel78Architecture.oddCount` | def | 12093 | propext, Classical.choice, Quot.sound |
| 1334 | `CollatzLevel78Architecture.cesaroMean` | def | 12097 | propext, Classical.choice, Quot.sound |
| 1335 | `CollatzLevel78Architecture.thetaCrit` | def | 12101 | propext, Classical.choice, Quot.sound |
| 1336 | `CollatzLevel78Architecture.HasOddFrequencyLimSupBelow` | def | 12104 | propext, Classical.choice, Quot.sound |
| 1337 | `CollatzLevel78Architecture.DiophantineFinitePrefixRigidity` | structure | 12108 | propext, Classical.choice, Quot.sound |
| 1338 | `CollatzLevel78Architecture.BoundedOrbit` | def | 12112 | Nessuno |
| 1339 | `CollatzLevel78Architecture.EveryPositiveOrbitBounded` | def | 12116 | Nessuno |
| 1340 | `CollatzLevel78Architecture.ReachesOne` | def | 12120 | Nessuno |
| 1341 | `CollatzLevel78Architecture.PositivePeriodicPoint` | def | 12124 | Nessuno |
| 1342 | `CollatzLevel78Architecture.OnlyTrivialPositiveCycles` | def | 12128 | Nessuno |
| 1343 | `CollatzLevel78Architecture.StrictDescent` | def | 12132 | Nessuno |
| 1344 | `CollatzLevel78Architecture.NoOddOverflowOrbit` | def | 12136 | propext, Quot.sound |
| 1345 | `CollatzLevel78Architecture.NonoverflowLyapunovInput` | structure | 12142 | propext, Classical.choice, Quot.sound |
| 1346 | `CollatzLevel78Architecture.ClosedPeriodRatio` | def | 12151 | propext, Classical.choice, Quot.sound |
| 1347 | `CollatzLevel78Architecture.IsLogTwoDivLogThreeConvergent` | def | 12157 | propext, Classical.choice, Quot.sound |
| 1348 | `CollatzLevel78Architecture.ConvergentPeriodicPoint` | def | 12163 | propext, Classical.choice, Quot.sound |
| 1349 | `CollatzLevel78Architecture.SmallHeightPeriodicPoint` | def | 12168 | Nessuno |
| 1350 | `CollatzLevel78Architecture.SmallHeightResidualCycleExclusion` | def | 12174 | Nessuno |
| 1351 | `CollatzLevel78Architecture.ConvergentCycleExclusion` | def | 12180 | propext, Classical.choice, Quot.sound |
| 1352 | `CollatzLevel78Architecture.NonconvergentResidualCycleExclusion` | def | 12186 | propext, Classical.choice, Quot.sound |
| 1353 | `CollatzLevel78Architecture.Level6_DiophantineContinuedFractionInput` | structure | 12192 | Nessuno |
| 1354 | `CollatzLevel78Architecture.Level7_PenultimateBakerConvergentBridge` | structure | 12201 | propext, Classical.choice, Quot.sound |
| 1355 | `CollatzLevel78Architecture.Level8_CompleteCollatzConjecture` | def | 12208 | Nessuno |
| 1356 | `CollatzLevel78Architecture.iterate_pos` | theorem | 12212 | propext, Quot.sound |
| 1357 | `CollatzLevel78Architecture.exists_lt_iterate_eq_of_boundedOrbit` | theorem | 12221 | propext, Classical.choice, Quot.sound |
| 1358 | `CollatzLevel78Architecture.boundedOrbit_meets_positive_period` | theorem | 12230 | propext, Classical.choice, Quot.sound |
| 1359 | `CollatzLevel78Architecture.reachesOne_of_boundedOrbit` | theorem | 12240 | propext, Classical.choice, Quot.sound |
| 1360 | `CollatzLevel78Architecture.boundedOrbit_of_period` | theorem | 12254 | propext, Classical.choice, Quot.sound |
| 1361 | `CollatzLevel78Architecture.boundedOrbit_of_reaches_bounded` | theorem | 12265 | propext, Classical.choice, Quot.sound |
| 1362 | `CollatzLevel78Architecture.acceleratedStep_pos` | theorem | 12281 | propext, Classical.choice, Quot.sound |
| 1363 | `CollatzLevel78Architecture.acceleratedStep_zero` | theorem | 12287 | propext |
| 1364 | `CollatzLevel78Architecture.acceleratedStep_one` | theorem | 12290 | propext |
| 1365 | `CollatzLevel78Architecture.acceleratedStep_two` | theorem | 12293 | propext |
| 1366 | `CollatzLevel78Architecture.acceleratedOrbit_pos` | theorem | 12297 | propext, Classical.choice, Quot.sound |
| 1367 | `CollatzLevel78Architecture.accelerated_one_bounded` | theorem | 12302 | propext, Classical.choice, Quot.sound |
| 1368 | `CollatzLevel78Architecture.boundedOrbit_of_reachesOne` | theorem | 12307 | propext, Classical.choice, Quot.sound |
| 1369 | `CollatzLevel78Architecture.boundedOrbit_of_strictDescent` | theorem | 12312 | propext, Classical.choice, Quot.sound |
| 1370 | `CollatzLevel78Architecture.collatz_bounded_of_strictDescent` | theorem | 12336 | propext, Classical.choice, Quot.sound |
| 1371 | `CollatzLevel78Architecture.strictDescent_of_level6_and_level7` | theorem | 12343 | propext, Classical.choice, Quot.sound |
| 1372 | `CollatzLevel78Architecture.onlyTrivialPositiveCycles_of_level7` | theorem | 12358 | propext, Classical.choice, Quot.sound |
| 1373 | `CollatzLevel78Architecture.level6_and_level7_bounded` | theorem | 12369 | propext, Classical.choice, Quot.sound |
| 1374 | `CollatzLevel78Architecture.level6_and_level7_implies_level8` | theorem | 12378 | propext, Classical.choice, Quot.sound |
| 1375 | `CollatzLevel78Architecture.nonoverflowLyapunovInput_of_full` | theorem | 12390 | propext, Classical.choice, Quot.sound |
| 1376 | `CollatzLevel78Architecture.reachesOne_one` | theorem | 12397 | Nessuno |
| 1377 | `CollatzLevel78Architecture.reachesOne_two` | theorem | 12400 | propext |
| 1378 | `CollatzLevel78Architecture.acceleratedOrbit_zero_start` | theorem | 12404 | propext |
| 1379 | `CollatzLevel78Architecture.zero_never_reachesOne` | theorem | 12408 | propext |
| 1380 | `CollatzLevel78Architecture.three_not_noOddOverflowOrbit` | theorem | 12416 | propext, Classical.choice, Quot.sound |
| 1381 | `CollatzLevel6SmallPeriod.cycle_le_150_of_period_le_12` | theorem | 12439 | propext, Classical.choice, Quot.sound |
| 1382 | `CollatzLevel6SmallPeriod.smallPeriod_fin_certificate` | theorem | 12453 | Nessuno |
| 1383 | `CollatzLevel6SmallPeriod.no_cycle_of_three_le_of_period_le_12` | theorem | 12462 | propext, Classical.choice, Quot.sound |
| 1384 | `CollatzLevel6SmallPeriod.trivial_cycle_witnesses_preserved` | theorem | 12473 | propext, Classical.choice, Quot.sound |
| 1385 | `CollatzLevel6SmallPeriod.eq_one_or_two_of_cycle_of_period_le_12` | theorem | 12481 | propext, Classical.choice, Quot.sound |
| 1386 | `CollatzL6IndependentAudit.step` | def | 12506 | Nessuno |
| 1387 | `CollatzL6IndependentAudit.orbit` | def | 12510 | Nessuno |
| 1388 | `CollatzL6IndependentAudit.odds` | def | 12513 | Nessuno |
| 1389 | `CollatzL6IndependentAudit.correction` | def | 12518 | propext |
| 1390 | `CollatzL6IndependentAudit.step_pos` | theorem | 12525 | propext, Quot.sound |
| 1391 | `CollatzL6IndependentAudit.orbit_pos` | theorem | 12530 | propext, Quot.sound |
| 1392 | `CollatzL6IndependentAudit.trivial_orbit_length_four` | theorem | 12540 | propext, Classical.choice, Quot.sound |
| 1393 | `CollatzL6IndependentAudit.minimal_trivial_orbit_length_eight` | theorem | 12547 | propext, Classical.choice, Quot.sound |
| 1394 | `CollatzL6IndependentAudit.trivial_orbit_level3_data` | theorem | 12558 | propext, Classical.choice, Quot.sound |
| 1395 | `CollatzL6IndependentAudit.sharp_correction_bound_does_not_bound_numerator_by_one` | theorem | 12564 | propext, Classical.choice, Quot.sound |
| 1396 | `CollatzL6IndependentAudit.numerator_one_error_bound_false_on_actual_closed_orbit` | theorem | 12570 | propext, Classical.choice, Quot.sound |
| 1397 | `CollatzL6IndependentAudit.corrected_error_bound_on_actual_closed_orbit` | theorem | 12591 | propext, Classical.choice, Quot.sound |
| 1398 | `CollatzL6IndependentAudit.numerator_one_error_bound_false_on_minimal_closed_orbit` | theorem | 12612 | propext, Classical.choice, Quot.sound |
| 1399 | `CollatzL6IndependentAudit.legendre_of_correction_error_of_exact_threshold` | theorem | 12638 | propext, Classical.choice, Quot.sound |
| 1400 | `CollatzL6IndependentAudit.legendre_of_correction_error_of_threshold_le` | theorem | 12663 | propext, Classical.choice, Quot.sound |
| 1401 | `CollatzL6IndependentAudit.correction_threshold_le_of_cycle_equation` | theorem | 12687 | propext, Classical.choice, Quot.sound |
| 1402 | `CollatzL6IndependentAudit.legendre_of_correction_error_of_cycle_power_threshold` | theorem | 12706 | propext, Classical.choice, Quot.sound |
| 1403 | `CollatzL6IndependentAudit.exact_threshold_of_correction_le_three_pow` | theorem | 12720 | propext, Classical.choice, Quot.sound |
| 1404 | `CollatzL6IndependentAudit.abstract_threshold_countermodel_data` | theorem | 12734 | propext, Classical.choice, Quot.sound |
| 1405 | `CollatzL6IndependentAudit.abstract_threshold_countermodel_correct_error` | theorem | 12743 | propext, Classical.choice, Quot.sound |
| 1406 | `CollatzL6IndependentAudit.abstract_threshold_countermodel_legendre_fails` | theorem | 12764 | propext, Classical.choice, Quot.sound |
| 1407 | `CollatzL6IndependentAudit.zero_initial_convergent_fails_legendre_test` | theorem | 12803 | propext, Classical.choice, Quot.sound |
| 1408 | `CollatzL6IndependentAudit.one_half_convergent_fails_legendre_test` | theorem | 12814 | propext, Classical.choice, Quot.sound |
| 1409 | `CollatzL6IndependentAudit.forty_one_over_sixty_five_fails_legendre_test` | theorem | 12832 | propext, Classical.choice, Quot.sound |
| 1410 | `CollatzL6IndependentAudit.threePow_le_twoPow_of_cycle_equation` | theorem | 12867 | propext, Classical.choice, Quot.sound |
| 1411 | `CollatzL6IndependentAudit.PowerLegendreCondition` | def | 12883 | propext, Classical.choice, Quot.sound |
| 1412 | `CollatzL6IndependentAudit.above_candidates_power_opposite` | theorem | 12887 | propext |
| 1413 | `CollatzL6IndependentAudit.no_cycle_equation_one_one` | theorem | 12893 | propext, Classical.choice, Quot.sound |
| 1414 | `CollatzL6IndependentAudit.no_cycle_equation_665_1054` | theorem | 12900 | propext, Classical.choice, Quot.sound |
| 1415 | `CollatzL6IndependentAudit.powerLegendre_5_8` | theorem | 12907 | propext, Classical.choice, Quot.sound |
| 1416 | `CollatzL6IndependentAudit.powerLegendre_306_485` | theorem | 12913 | propext, Classical.choice, Quot.sound |
| 1417 | `CollatzL6IndependentAudit.powerLegendre_15601_24727` | theorem | 12919 | propext, Classical.choice, Quot.sound |
| 1418 | `CollatzL6IndependentAudit.not_powerLegendre_0_1` | theorem | 12925 | propext, Classical.choice, Quot.sound |
| 1419 | `CollatzL6IndependentAudit.not_powerLegendre_1_2` | theorem | 12931 | propext, Classical.choice, Quot.sound |
| 1420 | `CollatzL6IndependentAudit.not_powerLegendre_41_65` | theorem | 12938 | propext, Classical.choice, Quot.sound |
| 1421 | `CollatzContinuedFractions.thetaCrit` | abbrev | 12947 | propext, Classical.choice, Quot.sound |
| 1422 | `CollatzContinuedFractions.cycleLogGap` | abbrev | 12950 | propext, Classical.choice, Quot.sound |
| 1423 | `CollatzContinuedFractions.rationalSlope` | abbrev | 12953 | propext, Classical.choice, Quot.sound |
| 1424 | `CollatzContinuedFractions.acceleratedStep` | abbrev | 12956 | Nessuno |
| 1425 | `CollatzContinuedFractions.acceleratedOrbit` | abbrev | 12959 | Nessuno |
| 1426 | `CollatzContinuedFractions.cycleOdds` | abbrev | 12963 | Nessuno |
| 1427 | `CollatzContinuedFractions.AllOddOverflow` | abbrev | 12966 | propext, Quot.sound |
| 1428 | `CollatzContinuedFractions.NoOddOverflow` | abbrev | 12970 | propext, Quot.sound |
| 1429 | `CollatzContinuedFractions.size_orbit_balance` | theorem | 12974 | propext, Classical.choice, Quot.sound |
| 1430 | `CollatzContinuedFractions.size_orbit_add_k_le` | theorem | 12980 | propext, Classical.choice, Quot.sound |
| 1431 | `CollatzContinuedFractions.size_orbit_add_k_eq_iff_allOddOverflow` | theorem | 12985 | propext, Classical.choice, Quot.sound |
| 1432 | `CollatzContinuedFractions.size_orbit_add_k_eq_of_noOddOverflow` | theorem | 12991 | propext, Classical.choice, Quot.sound |
| 1433 | `CollatzContinuedFractions.legendre_of_exact_hypothesis` | theorem | 12997 | propext, Classical.choice, Quot.sound |
| 1434 | `CollatzContinuedFractions.cfPrefix_logRatio` | theorem | 13003 | propext, Classical.choice, Quot.sound |
| 1435 | `CollatzContinuedFractions.convs_logRatio_0` | theorem | 13007 | propext, Classical.choice, Quot.sound |
| 1436 | `CollatzContinuedFractions.convs_logRatio_1` | theorem | 13011 | propext, Classical.choice, Quot.sound |
| 1437 | `CollatzContinuedFractions.convs_logRatio_2` | theorem | 13015 | propext, Classical.choice, Quot.sound |
| 1438 | `CollatzContinuedFractions.convs_logRatio_3` | theorem | 13019 | propext, Classical.choice, Quot.sound |
| 1439 | `CollatzContinuedFractions.convs_logRatio_4` | theorem | 13023 | propext, Classical.choice, Quot.sound |
| 1440 | `CollatzContinuedFractions.convs_logRatio_5` | theorem | 13027 | propext, Classical.choice, Quot.sound |
| 1441 | `CollatzContinuedFractions.convs_logRatio_6` | theorem | 13031 | propext, Classical.choice, Quot.sound |
| 1442 | `CollatzContinuedFractions.convs_logRatio_7` | theorem | 13035 | propext, Classical.choice, Quot.sound |
| 1443 | `CollatzContinuedFractions.convs_logRatio_8` | theorem | 13039 | propext, Classical.choice, Quot.sound |
| 1444 | `CollatzContinuedFractions.convs_logRatio_9` | theorem | 13043 | propext, Classical.choice, Quot.sound |
| 1445 | `CollatzContinuedFractions.convs_logRatio_10` | theorem | 13047 | propext, Classical.choice, Quot.sound |
| 1446 | `CollatzContinuedFractions.slope_lt_logRatio_of_power_lt` | theorem | 13052 | propext, Classical.choice, Quot.sound |
| 1447 | `CollatzContinuedFractions.cycle_logRatio_error_int` | theorem | 13058 | propext, Classical.choice, Quot.sound |
| 1448 | `CollatzContinuedFractions.cycle_exists_convs_int` | theorem | 13066 | propext, Classical.choice, Quot.sound |
| 1449 | `CollatzContinuedFractions.cycle_exists_convs_of_correction_le` | theorem | 13075 | propext, Classical.choice, Quot.sound |
| 1450 | `CollatzContinuedFractions.cycle_le_150_of_period_le_12` | theorem | 13086 | propext, Classical.choice, Quot.sound |
| 1451 | `CollatzContinuedFractions.no_cycle_of_three_le_of_period_le_12` | theorem | 13091 | propext, Classical.choice, Quot.sound |
| 1452 | `CollatzContinuedFractions.eq_one_or_two_of_cycle_of_period_le_12` | theorem | 13096 | propext, Classical.choice, Quot.sound |
| 1453 | `CollatzContinuedFractions.cycle_add_two_pow_div_gap_le_original_ratio` | theorem | 13102 | propext, Classical.choice, Quot.sound |
| 1454 | `CollatzContinuedFractions.correction_bound_eq_iff_oddSuffix` | theorem | 13111 | propext, Classical.choice, Quot.sound |
| 1455 | `CollatzContinuedFractions.cycle_exists_convs_of_power_threshold` | theorem | 13119 | propext, Classical.choice, Quot.sound |
| 1456 | `CollatzContinuedFractions.Level6_DiophantineContinuedFractionInput` | abbrev | 13141 | Nessuno |
| 1457 | `CollatzContinuedFractions.Level7_PenultimateBakerConvergentBridge` | abbrev | 13145 | propext, Classical.choice, Quot.sound |
| 1458 | `CollatzContinuedFractions.Level8_CompleteCollatzConjecture` | abbrev | 13149 | Nessuno |
| 1459 | `CollatzContinuedFractions.level6_and_level7_implies_level8` | theorem | 13153 | propext, Classical.choice, Quot.sound |
| 1460 | `CollatzPenultimateBit.acceleratedStep` | def | 13194 | Nessuno |
| 1461 | `CollatzPenultimateBit.acceleratedOrbit` | def | 13198 | Nessuno |
| 1462 | `CollatzPenultimateBit.acceleratedOrbit_zero` | theorem | 13200 | Nessuno |
| 1463 | `CollatzPenultimateBit.acceleratedOrbit_succ` | theorem | 13202 | propext, Quot.sound |
| 1464 | `CollatzPenultimateBit.cycleOdds` | def | 13207 | Nessuno |
| 1465 | `CollatzPenultimateBit.cycleOdds_zero` | theorem | 13211 | Nessuno |
| 1466 | `CollatzPenultimateBit.IsOddNonoverflow` | def | 13214 | propext, Quot.sound |
| 1467 | `CollatzPenultimateBit.isOddNonoverflowDecidable` | instance | 13217 | propext, Quot.sound |
| 1468 | `CollatzPenultimateBit.oddNonoverflows` | def | 13222 | propext, Quot.sound |
| 1469 | `CollatzPenultimateBit.oddNonoverflows_zero` | theorem | 13226 | propext, Quot.sound |
| 1470 | `CollatzPenultimateBit.AllOddOverflow` | def | 13229 | propext, Quot.sound |
| 1471 | `CollatzPenultimateBit.NoOddOverflow` | def | 13234 | propext, Quot.sound |
| 1472 | `CollatzPenultimateBit.acceleratedStep_pos` | theorem | 13240 | propext, Quot.sound |
| 1473 | `CollatzPenultimateBit.acceleratedOrbit_pos` | theorem | 13244 | propext, Quot.sound |
| 1474 | `CollatzPenultimateBit.two_mul_acceleratedStep_of_even` | theorem | 13252 | propext, Quot.sound |
| 1475 | `CollatzPenultimateBit.two_mul_acceleratedStep_of_odd` | theorem | 13260 | propext, Quot.sound |
| 1476 | `CollatzPenultimateBit.size_acceleratedStep_add_one_of_even_pos` | theorem | 13269 | propext, Classical.choice, Quot.sound |
| 1477 | `CollatzPenultimateBit.lt_acceleratedStep_of_odd` | theorem | 13286 | propext, Quot.sound |
| 1478 | `CollatzPenultimateBit.size_acceleratedStep_bounds_of_odd_pos` | theorem | 13292 | propext, Classical.choice, Quot.sound |
| 1479 | `CollatzPenultimateBit.size_acceleratedStep_of_odd_overflow` | theorem | 13309 | propext, Classical.choice, Quot.sound |
| 1480 | `CollatzPenultimateBit.size_acceleratedStep_of_odd_nonoverflow` | theorem | 13322 | propext, Classical.choice, Quot.sound |
| 1481 | `CollatzPenultimateBit.cycleOdds_succ_of_even` | theorem | 13336 | propext |
| 1482 | `CollatzPenultimateBit.cycleOdds_succ_of_odd` | theorem | 13341 | propext |
| 1483 | `CollatzPenultimateBit.oddNonoverflows_succ_of_even` | theorem | 13346 | propext, Quot.sound |
| 1484 | `CollatzPenultimateBit.oddNonoverflows_succ_of_overflow` | theorem | 13354 | propext, Quot.sound |
| 1485 | `CollatzPenultimateBit.oddNonoverflows_succ_of_nonoverflow` | theorem | 13364 | propext, Quot.sound |
| 1486 | `CollatzPenultimateBit.size_orbit_balance` | theorem | 13377 | propext, Classical.choice, Quot.sound |
| 1487 | `CollatzPenultimateBit.size_orbit_add_k_le` | theorem | 13404 | propext, Classical.choice, Quot.sound |
| 1488 | `CollatzPenultimateBit.oddNonoverflows_eq_zero_iff_allOddOverflow` | theorem | 13410 | propext, Quot.sound |
| 1489 | `CollatzPenultimateBit.size_orbit_add_k_eq_iff_allOddOverflow` | theorem | 13447 | propext, Classical.choice, Quot.sound |
| 1490 | `CollatzPenultimateBit.size_orbit_add_k_eq_of_allOddOverflow` | theorem | 13455 | propext, Classical.choice, Quot.sound |
| 1491 | `CollatzPenultimateBit.oddNonoverflows_eq_cycleOdds_of_noOddOverflow` | theorem | 13462 | propext, Quot.sound |
| 1492 | `CollatzPenultimateBit.size_orbit_add_k_eq_of_noOddOverflow` | theorem | 13481 | propext, Classical.choice, Quot.sound |
| 1493 | `CollatzPenultimateBit.test_zero_time` | theorem | 13490 | propext, Quot.sound |
| 1494 | `CollatzPenultimateBit.test_zero_counterexample` | theorem | 13500 | propext, Quot.sound |
| 1495 | `CollatzPenultimateBit.test_one_allOddOverflow` | theorem | 13506 | propext, Quot.sound |
| 1496 | `CollatzPenultimateBit.test_nine_noOddOverflow` | theorem | 13517 | propext, Quot.sound |
| 1497 | `CollatzPenultimateBit.test_nine_two_steps` | theorem | 13528 | propext, Quot.sound |
| 1498 | `CollatzLevel7Carry.acceleratedStep` | def | 13563 | Nessuno |
| 1499 | `CollatzLevel7Carry.acceleratedOrbit` | def | 13567 | Nessuno |
| 1500 | `CollatzLevel7Carry.acceleratedOrbit_zero` | theorem | 13569 | Nessuno |
| 1501 | `CollatzLevel7Carry.acceleratedOrbit_succ` | theorem | 13571 | propext, Quot.sound |
| 1502 | `CollatzLevel7Carry.cycleOdds` | def | 13576 | Nessuno |
| 1503 | `CollatzLevel7Carry.cycleOdds_zero` | theorem | 13580 | Nessuno |
| 1504 | `CollatzLevel7Carry.BlockBitBound` | def | 13583 | propext, Quot.sound |
| 1505 | `CollatzLevel7Carry.NoPositiveTimeSizeDecrease` | def | 13588 | propext, Quot.sound |
| 1506 | `CollatzLevel7Carry.size_lt_of_add_le_of_two_mul_lt` | theorem | 13592 | propext, Quot.sound |
| 1507 | `CollatzLevel7Carry.size_orbit_lt_of_two_mul_odds_lt` | theorem | 13598 | propext, Quot.sound |
| 1508 | `CollatzLevel7Carry.prefix_odds_lower_bound` | theorem | 13605 | propext, Quot.sound |
| 1509 | `CollatzLevel7Carry.prefix_nonoverflow_balance` | theorem | 13615 | propext, Quot.sound |
| 1510 | `CollatzLevel7Carry.even_steps_le_odd_overflows_of_balance` | theorem | 13627 | propext, Quot.sound |
| 1511 | `CollatzLevel7Carry.lt_of_size_lt_size` | theorem | 13637 | propext, Classical.choice, Quot.sound |
| 1512 | `CollatzLevel7Carry.CarryOverflowNonPersistence` | def | 13648 | propext, Quot.sound |
| 1513 | `CollatzLevel7Carry.BoundedOrbit` | def | 13654 | Nessuno |
| 1514 | `CollatzLevel7Carry.EveryPositiveOrbitBounded` | def | 13658 | Nessuno |
| 1515 | `CollatzLevel7Carry.StrictDescent` | def | 13662 | Nessuno |
| 1516 | `CollatzLevel7Carry.ReachesOne` | def | 13666 | Nessuno |
| 1517 | `CollatzLevel7Carry.Level8_CompleteCollatzConjecture` | def | 13670 | Nessuno |
| 1518 | `CollatzLevel7Carry.iterate_pos` | theorem | 13674 | propext, Quot.sound |
| 1519 | `CollatzLevel7Carry.acceleratedStep_pos` | theorem | 13683 | propext, Classical.choice, Quot.sound |
| 1520 | `CollatzLevel7Carry.acceleratedOrbit_pos` | theorem | 13690 | propext, Classical.choice, Quot.sound |
| 1521 | `CollatzLevel7Carry.acceleratedStep_two` | theorem | 13694 | propext |
| 1522 | `CollatzLevel7Carry.reachesOne_two` | theorem | 13698 | propext |
| 1523 | `CollatzLevel7Carry.reachesOne_one` | theorem | 13702 | Nessuno |
| 1524 | `CollatzLevel7Carry.large_descent_of_carryOverflowNonPersistence` | theorem | 13706 | propext, Classical.choice, Quot.sound |
| 1525 | `CollatzLevel7Carry.strictDescent_of_carryOverflowNonPersistence` | theorem | 13719 | propext, Classical.choice, Quot.sound |
| 1526 | `CollatzLevel7Carry.boundedOrbit_of_period` | theorem | 13729 | propext, Classical.choice, Quot.sound |
| 1527 | `CollatzLevel7Carry.boundedOrbit_of_reaches_bounded` | theorem | 13739 | propext, Classical.choice, Quot.sound |
| 1528 | `CollatzLevel7Carry.accelerated_one_bounded` | theorem | 13755 | propext, Classical.choice, Quot.sound |
| 1529 | `CollatzLevel7Carry.boundedOrbit_of_strictDescent` | theorem | 13760 | propext, Classical.choice, Quot.sound |
| 1530 | `CollatzLevel7Carry.carryOverflowNonPersistence_bounded` | theorem | 13785 | propext, Classical.choice, Quot.sound |
| 1531 | `CollatzLevel7Carry.reachesOne_of_strictDescent` | theorem | 13795 | propext, Quot.sound |
| 1532 | `CollatzLevel7Carry.carryOverflowNonPersistence_implies_level8` | theorem | 13815 | propext, Classical.choice, Quot.sound |
| 1533 | `CollatzLevel7Carry.carryOverflowNonPersistence_of_level8` | theorem | 13826 | propext, Quot.sound |
| 1534 | `CollatzLevel7Carry.carryOverflowNonPersistence_iff_level8` | theorem | 13844 | propext, Classical.choice, Quot.sound |
| 1535 | `CollatzLevel7Carry.abstractOverflowValue` | def | 13858 | propext |
| 1536 | `CollatzLevel7Carry.abstractOverflowOdds` | def | 13861 | Nessuno |
| 1537 | `CollatzLevel7Carry.abstractOverflowValue_zero` | theorem | 13863 | propext |
| 1538 | `CollatzLevel7Carry.abstractOverflow_balance` | theorem | 13867 | propext, Quot.sound |
| 1539 | `CollatzLevel7Carry.abstractOverflow_prefix_density` | theorem | 13875 | propext, Quot.sound |
| 1540 | `CollatzLevel7Carry.abstractOverflow_no_descent` | theorem | 13882 | propext, Classical.choice, Quot.sound |
| 1541 | `CollatzLevel7Carry.abstractOverflow_balance_density_not_descent` | theorem | 13897 | propext, Classical.choice, Quot.sound |
| 1542 | `CollatzPenultimateBridge.acceleratedStep` | def | 13934 | Nessuno |
| 1543 | `CollatzPenultimateBridge.acceleratedOrbit` | def | 13938 | Nessuno |
| 1544 | `CollatzPenultimateBridge.acceleratedOrbit_zero` | theorem | 13940 | Nessuno |
| 1545 | `CollatzPenultimateBridge.acceleratedOrbit_succ` | theorem | 13942 | propext, Quot.sound |
| 1546 | `CollatzPenultimateBridge.BoundedOrbit` | def | 13947 | Nessuno |
| 1547 | `CollatzPenultimateBridge.EveryPositiveOrbitBounded` | def | 13951 | Nessuno |
| 1548 | `CollatzPenultimateBridge.ReachesOne` | def | 13955 | Nessuno |
| 1549 | `CollatzPenultimateBridge.PositivePeriodicPoint` | def | 13959 | Nessuno |
| 1550 | `CollatzPenultimateBridge.OnlyTrivialPositiveCycles` | def | 13963 | Nessuno |
| 1551 | `CollatzPenultimateBridge.StrictDescent` | def | 13967 | Nessuno |
| 1552 | `CollatzPenultimateBridge.Level8_CompleteCollatzConjecture` | def | 13971 | Nessuno |
| 1553 | `CollatzPenultimateBridge.FinitePositiveCycleExclusion` | def | 13976 | Nessuno |
| 1554 | `CollatzPenultimateBridge.LargePositiveCycleExclusion` | def | 13981 | Nessuno |
| 1555 | `CollatzPenultimateBridge.EffectiveBakerLogLinearBound` | structure | 13988 | propext, Classical.choice, Quot.sound |
| 1556 | `CollatzPenultimateBridge.CarryOverflowNonPersistence` | def | 14005 | propext, Quot.sound |
| 1557 | `CollatzPenultimateBridge.PenultimateCollatzBridge` | structure | 14016 | propext, Classical.choice, Quot.sound |
| 1558 | `CollatzPenultimateBridge.lt_of_size_lt` | theorem | 14021 | propext, Classical.choice, Quot.sound |
| 1559 | `CollatzPenultimateBridge.strictDescent_of_carryOverflowNonPersistence` | theorem | 14029 | propext, Classical.choice, Quot.sound |
| 1560 | `CollatzPenultimateBridge.iterate_pos` | theorem | 14042 | propext, Quot.sound |
| 1561 | `CollatzPenultimateBridge.acceleratedStep_pos` | theorem | 14051 | propext, Classical.choice, Quot.sound |
| 1562 | `CollatzPenultimateBridge.acceleratedStep_zero` | theorem | 14057 | propext |
| 1563 | `CollatzPenultimateBridge.acceleratedStep_one` | theorem | 14060 | propext |
| 1564 | `CollatzPenultimateBridge.acceleratedStep_two` | theorem | 14063 | propext |
| 1565 | `CollatzPenultimateBridge.acceleratedOrbit_pos` | theorem | 14067 | propext, Classical.choice, Quot.sound |
| 1566 | `CollatzPenultimateBridge.reachesOne_of_strictDescent` | theorem | 14074 | propext, Quot.sound |
| 1567 | `CollatzPenultimateBridge.level8_of_carry` | theorem | 14094 | propext, Classical.choice, Quot.sound |
| 1568 | `CollatzPenultimateBridge.carry_of_level8` | theorem | 14103 | propext, Quot.sound |
| 1569 | `CollatzPenultimateBridge.carry_iff_level8` | theorem | 14117 | propext, Classical.choice, Quot.sound |
| 1570 | `CollatzPenultimateBridge.level7_penultimate_implies_level8` | theorem | 14124 | propext, Classical.choice, Quot.sound |
| 1571 | `CollatzPenultimateBridge.exists_lt_iterate_eq_of_boundedOrbit` | theorem | 14130 | propext, Classical.choice, Quot.sound |
| 1572 | `CollatzPenultimateBridge.boundedOrbit_meets_positive_period` | theorem | 14139 | propext, Classical.choice, Quot.sound |
| 1573 | `CollatzPenultimateBridge.boundedOrbit_of_period` | theorem | 14148 | propext, Classical.choice, Quot.sound |
| 1574 | `CollatzPenultimateBridge.accelerated_one_bounded` | theorem | 14158 | propext, Classical.choice, Quot.sound |
| 1575 | `CollatzPenultimateBridge.boundedOrbit_of_reaches_bounded` | theorem | 14164 | propext, Classical.choice, Quot.sound |
| 1576 | `CollatzPenultimateBridge.boundedOrbit_of_reachesOne` | theorem | 14180 | propext, Classical.choice, Quot.sound |
| 1577 | `CollatzPenultimateBridge.boundedOrbit_of_strictDescent` | theorem | 14185 | propext, Classical.choice, Quot.sound |
| 1578 | `CollatzPenultimateBridge.everyPositiveOrbitBounded_of_carry` | theorem | 14209 | propext, Classical.choice, Quot.sound |
| 1579 | `CollatzPenultimateBridge.penultimate_bounded` | theorem | 14218 | propext, Classical.choice, Quot.sound |
| 1580 | `CollatzPenultimateBridge.reachesOne_of_boundedOrbit` | theorem | 14225 | propext, Classical.choice, Quot.sound |
| 1581 | `CollatzPenultimateBridge.level8_of_carry_and_cycles` | theorem | 14239 | propext, Classical.choice, Quot.sound |
| 1582 | `CollatzPenultimateBridge.accelerated_orbit_one_eq_one_or_two` | theorem | 14249 | propext, Quot.sound |
| 1583 | `CollatzPenultimateBridge.onlyTrivialPositiveCycles_of_level8` | theorem | 14262 | propext, Quot.sound |
| 1584 | `CollatzPenultimateBridge.level8_iff_cycles_of_carry` | theorem | 14293 | propext, Classical.choice, Quot.sound |
| 1585 | `CollatzPenultimateBridge.onlyTrivialPositiveCycles_of_finite_and_large` | theorem | 14300 | propext, Quot.sound |
| 1586 | `CollatzPenultimateBridge.onlyTrivialPositiveCycles_of_baker_and_large` | theorem | 14313 | propext, Classical.choice, Quot.sound |
| 1587 | `CollatzPenultimateBridge.level8_of_penultimate_and_cycles` | theorem | 14321 | propext, Classical.choice, Quot.sound |
| 1588 | `CollatzPenultimateBridge.level8_of_penultimate_and_large` | theorem | 14329 | propext, Classical.choice, Quot.sound |
| 1589 | `CollatzPenultimateBridge.level8_iff_cycles_of_penultimate` | theorem | 14338 | propext, Classical.choice, Quot.sound |
| 1590 | `CollatzPenultimateBridge.reachesOne_one` | theorem | 14344 | Nessuno |
| 1591 | `CollatzPenultimateBridge.reachesOne_two` | theorem | 14347 | propext |
| 1592 | `CollatzPenultimateBridge.acceleratedOrbit_zero_start` | theorem | 14352 | propext |
| 1593 | `CollatzPenultimateBridge.zero_never_reachesOne` | theorem | 14355 | propext |
| 1594 | `CollatzLevel7FiniteKernel.acceleratedStep` | def | 14382 | Nessuno |
| 1595 | `CollatzLevel7FiniteKernel.acceleratedOrbit` | def | 14386 | Nessuno |
| 1596 | `CollatzLevel7FiniteKernel.acceleratedOrbit_zero` | theorem | 14388 | Nessuno |
| 1597 | `CollatzLevel7FiniteKernel.acceleratedOrbit_succ` | theorem | 14390 | propext, Quot.sound |
| 1598 | `CollatzLevel7FiniteKernel.cycleOdds` | def | 14395 | Nessuno |
| 1599 | `CollatzLevel7FiniteKernel.cycleCorrection` | def | 14400 | propext |
| 1600 | `CollatzLevel7FiniteKernel.cycleOdds_zero` | theorem | 14406 | Nessuno |
| 1601 | `CollatzLevel7FiniteKernel.cycleCorrection_zero` | theorem | 14408 | propext |
| 1602 | `CollatzLevel7FiniteKernel.cycleOdds_succ_of_even` | theorem | 14410 | propext |
| 1603 | `CollatzLevel7FiniteKernel.cycleOdds_succ_of_odd` | theorem | 14415 | propext |
| 1604 | `CollatzLevel7FiniteKernel.cycleCorrection_succ_of_even` | theorem | 14420 | propext |
| 1605 | `CollatzLevel7FiniteKernel.cycleCorrection_succ_of_odd` | theorem | 14425 | propext |
| 1606 | `CollatzLevel7FiniteKernel.two_pow_mul_orbit_eq_three_pow_mul_add_correction` | theorem | 14431 | propext, Classical.choice, Quot.sound |
| 1607 | `CollatzLevel7FiniteKernel.cycle_eq_add` | theorem | 14467 | propext, Classical.choice, Quot.sound |
| 1608 | `CollatzLevel7FiniteKernel.cycleOdds_le` | theorem | 14472 | propext |
| 1609 | `CollatzLevel7FiniteKernel.cycleCorrection_scaled_bound` | theorem | 14483 | propext, Classical.choice, Quot.sound |
| 1610 | `CollatzLevel7FiniteKernel.AffineCycleData` | def | 14514 | propext |
| 1611 | `CollatzLevel7FiniteKernel.affine_cycle_le_572_of_period_le_19` | theorem | 14520 | propext, Classical.choice, Quot.sound |
| 1612 | `CollatzLevel7FiniteKernel.affineCycleData_of_cycle` | theorem | 14530 | propext, Classical.choice, Quot.sound |
| 1613 | `CollatzLevel7FiniteKernel.cycle_le_572_of_period_le_19` | theorem | 14536 | propext, Classical.choice, Quot.sound |
| 1614 | `CollatzLevel7FiniteKernel.smallPeriod19_fin_certificate` | theorem | 14544 | Nessuno |
| 1615 | `CollatzLevel7FiniteKernel.no_cycle_of_three_le_of_period_le_19` | theorem | 14552 | propext, Classical.choice, Quot.sound |
| 1616 | `CollatzLevel7FiniteKernel.trivial_cycle_witnesses_preserved` | theorem | 14563 | propext, Classical.choice, Quot.sound |
| 1617 | `CollatzLevel7FiniteKernel.eq_one_or_two_of_cycle_of_period_le_19` | theorem | 14570 | propext, Classical.choice, Quot.sound |
| 1618 | `CollatzLevel7FiniteKernel.affine_countermodel_3_5_3_15` | theorem | 14579 | propext, Classical.choice, Quot.sound |
| 1619 | `CollatzLevel7FiniteKernel.affine_countermodel_actual_orbit` | theorem | 14583 | propext, Classical.choice, Quot.sound |
| 1620 | `CollatzLevel7FiniteKernel.affine_countermodel_actual_parameters` | theorem | 14587 | propext, Quot.sound |
| 1621 | `CollatzLevel7FiniteKernel.affine_bound_sharp_witness` | theorem | 14593 | propext, Classical.choice, Quot.sound |
| 1622 | `CollatzLevel7FiniteKernel.affine_bound_sharp_failure` | theorem | 14598 | propext, Classical.choice, Quot.sound |
| 1623 | `CollatzLevel7FiniteKernel.denominator_19_ratio` | theorem | 14602 | propext, Classical.choice, Quot.sound |
| 1624 | `CollatzLevel7FiniteKernel.denominator_19_ratio_has_negative_gap` | theorem | 14608 | propext, Classical.choice, Quot.sound |
| 1625 | `CollatzLevel7FiniteKernel.cycleOdds_le_11_of_period_19` | theorem | 14613 | propext, Classical.choice, Quot.sound |
| 1626 | `CollatzLevel7SharpDelta.logDelta` | def | 14639 | propext, Classical.choice, Quot.sound |
| 1627 | `CollatzLevel7SharpDelta.exponent_lt_of_three_pow_lt_two_pow` | theorem | 14644 | propext, Quot.sound |
| 1628 | `CollatzLevel7SharpDelta.cycle_equation_real` | theorem | 14652 | propext, Classical.choice, Quot.sound |
| 1629 | `CollatzLevel7SharpDelta.correction_bound_real` | theorem | 14663 | propext, Classical.choice, Quot.sound |
| 1630 | `CollatzLevel7SharpDelta.scaled_gap_bound` | theorem | 14673 | propext, Classical.choice, Quot.sound |
| 1631 | `CollatzLevel7SharpDelta.normalized_gap_le` | theorem | 14685 | propext, Classical.choice, Quot.sound |
| 1632 | `CollatzLevel7SharpDelta.normalized_gap_le_quarter` | theorem | 14697 | propext, Classical.choice, Quot.sound |
| 1633 | `CollatzLevel7SharpDelta.normalized_gap_le_iff_correction_real` | theorem | 14714 | propext, Classical.choice, Quot.sound |
| 1634 | `CollatzLevel7SharpDelta.correction_bound_of_normalized_gap_le` | theorem | 14728 | propext, Classical.choice, Quot.sound |
| 1635 | `CollatzLevel7SharpDelta.normalized_gap_eq_iff_correction_real` | theorem | 14739 | propext, Classical.choice, Quot.sound |
| 1636 | `CollatzLevel7SharpDelta.logDelta_eq_log_ratio` | theorem | 14752 | propext, Classical.choice, Quot.sound |
| 1637 | `CollatzLevel7SharpDelta.logDelta_le_log_one_add` | theorem | 14758 | propext, Classical.choice, Quot.sound |
| 1638 | `CollatzLevel7SharpDelta.logDelta_le_log_quarter` | theorem | 14775 | propext, Classical.choice, Quot.sound |
| 1639 | `CollatzLevel7SharpDelta.logDelta_le_log_two_pow_add_three_div_four` | theorem | 14792 | propext, Classical.choice, Quot.sound |
| 1640 | `CollatzLevel7SharpDelta.logDelta_eq_log_one_add_of_correction_eq` | theorem | 14804 | propext, Classical.choice, Quot.sound |
| 1641 | `CollatzLevel7SharpDelta.logDelta_pos_of_three_pow_lt_two_pow` | theorem | 14821 | propext, Classical.choice, Quot.sound |
| 1642 | `CollatzLevel7SharpDelta.logDelta_lt_linear` | theorem | 14830 | propext, Classical.choice, Quot.sound |
| 1643 | `CollatzLevel7SharpDelta.logDelta_lt_two_pow_sub_one_div_four` | theorem | 14858 | propext, Classical.choice, Quot.sound |
| 1644 | `CollatzLevel7SharpDelta.logDelta_lt_two_pow_div_four` | theorem | 14873 | propext, Classical.choice, Quot.sound |
| 1645 | `CollatzLevel7SharpDelta.degenerate_zero_data` | theorem | 14885 | propext, Classical.choice, Quot.sound |
| 1646 | `CollatzLevel7Countermodels.delta` | def | 14904 | propext, Classical.choice, Quot.sound |
| 1647 | `CollatzLevel7Countermodels.delta_le_sharp_upper` | theorem | 14909 | propext, Classical.choice, Quot.sound |
| 1648 | `CollatzLevel7Countermodels.delta_le_sharp_upper_nat` | theorem | 14945 | propext, Classical.choice, Quot.sound |
| 1649 | `CollatzLevel7Countermodels.correction_iff_sharp_upper_at_three` | theorem | 14961 | propext, Classical.choice, Quot.sound |
| 1650 | `CollatzLevel7Countermodels.familyC` | def | 14992 | propext |
| 1651 | `CollatzLevel7Countermodels.three_pow_le_four_pow` | theorem | 14994 | propext, Classical.choice, Quot.sound |
| 1652 | `CollatzLevel7Countermodels.familyC_add` | theorem | 14997 | propext, Classical.choice, Quot.sound |
| 1653 | `CollatzLevel7Countermodels.family_power_gap` | theorem | 15002 | propext, Classical.choice, Quot.sound |
| 1654 | `CollatzLevel7Countermodels.four_mul_four_pow_le_six_pow` | theorem | 15007 | propext, Classical.choice, Quot.sound |
| 1655 | `CollatzLevel7Countermodels.family_correction_key` | theorem | 15017 | propext, Classical.choice, Quot.sound |
| 1656 | `CollatzLevel7Countermodels.family_cycle_eq` | theorem | 15026 | propext, Classical.choice, Quot.sound |
| 1657 | `CollatzLevel7Countermodels.family_correction_bound` | theorem | 15037 | propext, Classical.choice, Quot.sound |
| 1658 | `CollatzLevel7Countermodels.family_delta` | theorem | 15051 | propext, Classical.choice, Quot.sound |
| 1659 | `CollatzLevel7Countermodels.one_fifth_lt_log_four_div_three` | theorem | 15062 | propext, Classical.choice, Quot.sound |
| 1660 | `CollatzLevel7Countermodels.family_baker_exponent_one` | theorem | 15073 | propext, Classical.choice, Quot.sound |
| 1661 | `CollatzLevel7Countermodels.exists_family_tail_baker` | theorem | 15088 | propext, Classical.choice, Quot.sound |
| 1662 | `CollatzLevel7Countermodels.family_abstract_data` | theorem | 15110 | propext, Classical.choice, Quot.sound |
| 1663 | `CollatzLevel7Countermodels.family_delta_le_sharp_upper` | theorem | 15119 | propext, Classical.choice, Quot.sound |
| 1664 | `CollatzLevel7BakerRhinAudit.logGap` | def | 15151 | propext, Classical.choice, Quot.sound |
| 1665 | `CollatzLevel7BakerRhinAudit.EffectiveBakerLogLinearTail` | def | 15156 | propext, Classical.choice, Quot.sound |
| 1666 | `CollatzLevel7BakerRhinAudit.ExponentialTwoLogBound` | def | 15163 | propext, Classical.choice, Quot.sound |
| 1667 | `CollatzLevel7BakerRhinAudit.OddCountPolynomialBound` | def | 15169 | propext, Classical.choice, Quot.sound |
| 1668 | `CollatzLevel7BakerRhinAudit.exp_neg_mul_one_add_log` | theorem | 15176 | propext, Classical.choice, Quot.sound |
| 1669 | `CollatzLevel7BakerRhinAudit.logGap_pos_of_pow` | theorem | 15184 | propext, Classical.choice, Quot.sound |
| 1670 | `CollatzLevel7BakerRhinAudit.renormalize_oddCount` | theorem | 15194 | propext, Classical.choice, Quot.sound |
| 1671 | `CollatzLevel7BakerRhinAudit.effectiveTail_of_exponential` | theorem | 15214 | propext, Classical.choice, Quot.sound |
| 1672 | `CollatzLevel7BakerRhinAudit.effectiveTail_of_matveev_eight_eight` | theorem | 15230 | propext, Classical.choice, Quot.sound |
| 1673 | `CollatzLevel7BakerRhinAudit.effectiveTail_of_oddCount` | theorem | 15237 | propext, Classical.choice, Quot.sound |
| 1674 | `CollatzLevel7BakerRhinAudit.rhin_normalizing_constant` | theorem | 15263 | propext, Classical.choice, Quot.sound |
| 1675 | `CollatzLevel7BakerRhinAudit.SameWitnessComparison` | def | 15274 | propext, Classical.choice, Quot.sound |
| 1676 | `CollatzLevel7BakerRhinAudit.SharpLinearUpper` | def | 15281 | propext, Classical.choice, Quot.sound |
| 1677 | `CollatzLevel7BakerRhinAudit.SharpCorrectionComparison` | def | 15287 | propext, Classical.choice, Quot.sound |
| 1678 | `CollatzLevel7BakerRhinAudit.no_gap_of_sameWitnessComparison` | theorem | 15293 | propext, Classical.choice, Quot.sound |
| 1679 | `CollatzPenultimateBridge.cycleLogForm` | abbrev | 15313 | propext, Classical.choice, Quot.sound |
| 1680 | `CollatzPenultimateBridge.cycleLogForm_le_sharp_upper` | theorem | 15318 | propext, Classical.choice, Quot.sound |
| 1681 | `CollatzPenultimateBridge.cycleLogForm_lt_sharp_linear` | theorem | 15327 | propext, Classical.choice, Quot.sound |
| 1682 | `CollatzPenultimateBridge.carry_acceleratedStep_eq` | theorem | 15335 | propext, Quot.sound |
| 1683 | `CollatzPenultimateBridge.carry_acceleratedOrbit_eq` | theorem | 15341 | propext, Quot.sound |
| 1684 | `CollatzPenultimateBridge.carry_cycleOdds_eq` | theorem | 15347 | propext, Quot.sound |
| 1685 | `CollatzPenultimateBridge.carry_blockBitBound` | theorem | 15357 | propext, Classical.choice, Quot.sound |
| 1686 | `CollatzPenultimateBridge.carry_size_orbit_balance` | theorem | 15365 | propext, Classical.choice, Quot.sound |
| 1687 | `CollatzPenultimateBridge.finite_acceleratedStep_eq` | theorem | 15373 | propext, Quot.sound |
| 1688 | `CollatzPenultimateBridge.finite_acceleratedOrbit_eq` | theorem | 15379 | propext, Quot.sound |
| 1689 | `CollatzPenultimateBridge.finitePositiveCycleExclusion_19` | theorem | 15386 | propext, Classical.choice, Quot.sound |
| 1690 | `CollatzPenultimateBridge.onlyTrivialPositiveCycles_of_penultimate` | theorem | 15394 | propext, Classical.choice, Quot.sound |
| 1691 | `CollatzPenultimateBridge.penultimateCollatzBridge_iff` | theorem | 15402 | propext, Classical.choice, Quot.sound |
| 1692 | `CollatzPenultimateBridge.cesaroMean` | def | 15414 | propext, Classical.choice, Quot.sound |
| 1693 | `CollatzPenultimateBridge.thetaCrit` | def | 15417 | propext, Classical.choice, Quot.sound |
| 1694 | `CollatzPenultimateBridge.HasOddFrequencyLimSupBelow` | def | 15419 | propext, Classical.choice, Quot.sound |
| 1695 | `CollatzPenultimateBridge.NoOddOverflowOrbit` | def | 15423 | propext, Quot.sound |
| 1696 | `CollatzPenultimateBridge.ClosedPeriodRatio` | def | 15428 | Nessuno |
| 1697 | `CollatzPenultimateBridge.IsLogTwoDivLogThreeConvergent` | def | 15434 | propext, Classical.choice, Quot.sound |
| 1698 | `CollatzPenultimateBridge.ConvergentPeriodicPoint` | def | 15439 | propext, Classical.choice, Quot.sound |
| 1699 | `CollatzPenultimateBridge.SmallHeightPeriodicPoint` | def | 15443 | Nessuno |
| 1700 | `CollatzPenultimateBridge.SmallHeightResidualCycleExclusion` | def | 15449 | Nessuno |
| 1701 | `CollatzPenultimateBridge.ConvergentCycleExclusion` | def | 15452 | propext, Classical.choice, Quot.sound |
| 1702 | `CollatzPenultimateBridge.NonconvergentResidualCycleExclusion` | def | 15456 | propext, Classical.choice, Quot.sound |
| 1703 | `CollatzPenultimateBridge.LegacyCycleLyapunovObligations` | structure | 15463 | propext, Classical.choice, Quot.sound |
| 1704 | `CollatzPenultimateBridge.legacyObligations_of_penultimate` | theorem | 15477 | propext, Classical.choice, Quot.sound |
| 1705 | `CollatzMaster.standardStep` | def | 15517 | Nessuno |
| 1706 | `CollatzMaster.acceleratedStep` | def | 15521 | Nessuno |
| 1707 | `CollatzMaster.standardOrbit` | def | 15525 | Nessuno |
| 1708 | `CollatzMaster.acceleratedOrbit` | def | 15528 | Nessuno |
| 1709 | `CollatzMaster.standardOrbit_zero` | theorem | 15530 | Nessuno |
| 1710 | `CollatzMaster.acceleratedOrbit_zero` | theorem | 15532 | Nessuno |
| 1711 | `CollatzMaster.standardOrbit_succ` | theorem | 15534 | propext, Quot.sound |
| 1712 | `CollatzMaster.acceleratedOrbit_succ` | theorem | 15538 | propext, Quot.sound |
| 1713 | `CollatzMaster.exists_standard_orbit_eq_accelerated` | theorem | 15543 | propext, Quot.sound |
| 1714 | `CollatzMaster.StandardView` | def | 15563 | Nessuno |
| 1715 | `CollatzMaster.exists_standardView` | theorem | 15569 | propext, Quot.sound |
| 1716 | `CollatzMaster.exists_accelerated_orbit_eq_one_of_standard` | theorem | 15591 | propext, Classical.choice, Quot.sound |
| 1717 | `CollatzMaster.AcceleratedCollatzConjecture` | def | 15599 | Nessuno |
| 1718 | `CollatzMaster.StandardCollatzConjecture` | def | 15603 | Nessuno |
| 1719 | `CollatzMaster.acceleratedCollatz_iff_standardCollatz` | theorem | 15607 | propext, Classical.choice, Quot.sound |
| 1720 | `CollatzMaster.orbit_three_anchor` | theorem | 15620 | Nessuno |
| 1721 | `CollatzMaster.orbit_one_two_anchor` | theorem | 15625 | Nessuno |
| 1722 | `CollatzMaster.BoundedOrbit` | def | 15647 | Nessuno |
| 1723 | `CollatzMaster.EveryPositiveOrbitBounded` | def | 15651 | Nessuno |
| 1724 | `CollatzMaster.ReachesOne` | def | 15655 | Nessuno |
| 1725 | `CollatzMaster.PositivePeriodicPoint` | def | 15659 | Nessuno |
| 1726 | `CollatzMaster.OnlyTrivialPositiveCycles` | def | 15663 | Nessuno |
| 1727 | `CollatzMaster.StrictDescent` | def | 15667 | Nessuno |
| 1728 | `CollatzMaster.Level8_CompleteCollatzConjecture` | abbrev | 15671 | Nessuno |
| 1729 | `CollatzMaster.CarryOverflowNonPersistence` | def | 15673 | propext, Quot.sound |
| 1730 | `CollatzMaster.lt_of_size_lt` | theorem | 15678 | propext, Classical.choice, Quot.sound |
| 1731 | `CollatzMaster.strictDescent_of_carryOverflowNonPersistence` | theorem | 15686 | propext, Classical.choice, Quot.sound |
| 1732 | `CollatzMaster.iterate_pos` | theorem | 15699 | propext, Quot.sound |
| 1733 | `CollatzMaster.acceleratedStep_pos` | theorem | 15708 | propext, Classical.choice, Quot.sound |
| 1734 | `CollatzMaster.acceleratedStep_zero` | theorem | 15714 | propext |
| 1735 | `CollatzMaster.acceleratedStep_one` | theorem | 15717 | propext |
| 1736 | `CollatzMaster.acceleratedStep_two` | theorem | 15720 | propext |
| 1737 | `CollatzMaster.acceleratedOrbit_pos` | theorem | 15724 | propext, Classical.choice, Quot.sound |
| 1738 | `CollatzMaster.reachesOne_of_strictDescent` | theorem | 15731 | propext, Quot.sound |
| 1739 | `CollatzMaster.level8_of_carry` | theorem | 15751 | propext, Classical.choice, Quot.sound |
| 1740 | `CollatzMaster.carry_of_level8` | theorem | 15760 | propext, Quot.sound |
| 1741 | `CollatzMaster.carry_iff_level8` | theorem | 15774 | propext, Classical.choice, Quot.sound |
| 1742 | `CollatzMaster.exists_lt_iterate_eq_of_boundedOrbit` | theorem | 15779 | propext, Classical.choice, Quot.sound |
| 1743 | `CollatzMaster.boundedOrbit_meets_positive_period` | theorem | 15788 | propext, Classical.choice, Quot.sound |
| 1744 | `CollatzMaster.boundedOrbit_of_period` | theorem | 15797 | propext, Classical.choice, Quot.sound |
| 1745 | `CollatzMaster.accelerated_one_bounded` | theorem | 15807 | propext, Classical.choice, Quot.sound |
| 1746 | `CollatzMaster.boundedOrbit_of_reaches_bounded` | theorem | 15813 | propext, Classical.choice, Quot.sound |
| 1747 | `CollatzMaster.boundedOrbit_of_reachesOne` | theorem | 15829 | propext, Classical.choice, Quot.sound |
| 1748 | `CollatzMaster.boundedOrbit_of_strictDescent` | theorem | 15834 | propext, Classical.choice, Quot.sound |
| 1749 | `CollatzMaster.everyPositiveOrbitBounded_of_carry` | theorem | 15858 | propext, Classical.choice, Quot.sound |
| 1750 | `CollatzMaster.reachesOne_of_boundedOrbit` | theorem | 15867 | propext, Classical.choice, Quot.sound |
| 1751 | `CollatzMaster.level8_of_carry_and_cycles` | theorem | 15881 | propext, Classical.choice, Quot.sound |
| 1752 | `CollatzMaster.accelerated_orbit_one_eq_one_or_two` | theorem | 15891 | propext, Quot.sound |
| 1753 | `CollatzMaster.onlyTrivialPositiveCycles_of_level8` | theorem | 15904 | propext, Quot.sound |
| 1754 | `CollatzMaster.level8_iff_cycles_of_carry` | theorem | 15935 | propext, Classical.choice, Quot.sound |
| 1755 | `CollatzMaster.GlobalOrbitBounded` | abbrev | 15942 | Nessuno |
| 1756 | `CollatzMaster.BoxPointwise` | def | 15945 | Nessuno |
| 1757 | `CollatzMaster.collatz_master_equivalences` | theorem | 15948 | propext, Classical.choice, Quot.sound |
| 1758 | `CollatzMasterArchitecture.acceleratedStep` | def | 15998 | Nessuno |
| 1759 | `CollatzMasterArchitecture.acceleratedOrbit` | def | 16002 | Nessuno |
| 1760 | `CollatzMasterArchitecture.acceleratedOrbit_zero` | theorem | 16004 | Nessuno |
| 1761 | `CollatzMasterArchitecture.acceleratedOrbit_succ` | theorem | 16006 | propext, Quot.sound |
| 1762 | `CollatzMasterArchitecture.cycleOdds` | def | 16011 | Nessuno |
| 1763 | `CollatzMasterArchitecture.cycleCorrection` | def | 16016 | propext |
| 1764 | `CollatzMasterArchitecture.cycleOdds_zero` | theorem | 16022 | Nessuno |
| 1765 | `CollatzMasterArchitecture.cycleCorrection_zero` | theorem | 16024 | propext |
| 1766 | `CollatzMasterArchitecture.cycleOdds_succ_of_even` | theorem | 16026 | propext |
| 1767 | `CollatzMasterArchitecture.cycleOdds_succ_of_odd` | theorem | 16031 | propext |
| 1768 | `CollatzMasterArchitecture.cycleCorrection_succ_of_even` | theorem | 16036 | propext |
| 1769 | `CollatzMasterArchitecture.cycleCorrection_succ_of_odd` | theorem | 16041 | propext |
| 1770 | `CollatzMasterArchitecture.two_pow_mul_orbit_eq_three_pow_mul_add_correction` | theorem | 16047 | propext, Classical.choice, Quot.sound |
| 1771 | `CollatzMasterArchitecture.cycle_eq_add` | theorem | 16083 | propext, Classical.choice, Quot.sound |
| 1772 | `CollatzMasterArchitecture.cycleOdds_le` | theorem | 16088 | propext |
| 1773 | `CollatzMasterArchitecture.cycleCorrection_eq_zero_of_cycleOdds_eq_zero` | theorem | 16099 | propext, Quot.sound |
| 1774 | `CollatzMasterArchitecture.exists_correction_eq_two_pow_of_cycleOdds_eq_one` | theorem | 16113 | propext, Quot.sound |
| 1775 | `CollatzMasterArchitecture.oneOdd_equation_classification` | theorem | 16140 | propext, Classical.choice, Quot.sound |
| 1776 | `CollatzMasterArchitecture.oneOdd_equation_witness_one` | theorem | 16190 | propext |
| 1777 | `CollatzMasterArchitecture.oneOdd_equation_witness_two` | theorem | 16196 | propext |
| 1778 | `CollatzMasterArchitecture.oneOdd_cycle_classification` | theorem | 16202 | propext, Classical.choice, Quot.sound |
| 1779 | `CollatzMasterArchitecture.eq_one_or_two_of_cycle_of_cycleOdds_eq_one` | theorem | 16219 | propext, Classical.choice, Quot.sound |
| 1780 | `CollatzMasterArchitecture.oneOdd_cycle_start_eq_one_of_odd` | theorem | 16228 | propext, Classical.choice, Quot.sound |
| 1781 | `CollatzMasterArchitecture.zeroOdd_no_positive_cycle` | theorem | 16235 | propext, Classical.choice, Quot.sound |
| 1782 | `CollatzMasterArchitecture.cycleOdds_pos_of_cycle` | theorem | 16246 | propext, Classical.choice, Quot.sound |
| 1783 | `CollatzMasterArchitecture.OneOddPositiveCycleExclusion` | def | 16253 | Nessuno |
| 1784 | `CollatzMasterArchitecture.oneOddPositiveCycleExclusion` | theorem | 16257 | propext, Classical.choice, Quot.sound |
| 1785 | `CollatzMasterArchitecture.cycleCorrection_scaled_bound` | theorem | 16262 | propext, Classical.choice, Quot.sound |
| 1786 | `CollatzMasterArchitecture.AffineCycleData` | def | 16293 | propext |
| 1787 | `CollatzMasterArchitecture.affine_cycle_le_572_of_period_le_19` | theorem | 16299 | propext, Classical.choice, Quot.sound |
| 1788 | `CollatzMasterArchitecture.affineCycleData_of_cycle` | theorem | 16309 | propext, Classical.choice, Quot.sound |
| 1789 | `CollatzMasterArchitecture.cycle_le_572_of_period_le_19` | theorem | 16315 | propext, Classical.choice, Quot.sound |
| 1790 | `CollatzMasterArchitecture.smallPeriod19_fin_certificate` | theorem | 16323 | Nessuno |
| 1791 | `CollatzMasterArchitecture.no_cycle_of_three_le_of_period_le_19` | theorem | 16331 | propext, Classical.choice, Quot.sound |
| 1792 | `CollatzMasterArchitecture.trivial_cycle_witnesses_preserved` | theorem | 16342 | propext, Classical.choice, Quot.sound |
| 1793 | `CollatzMasterArchitecture.eq_one_or_two_of_cycle_of_period_le_19` | theorem | 16349 | propext, Classical.choice, Quot.sound |
| 1794 | `CollatzMasterArchitecture.FinitePositiveCycleExclusion` | def | 16358 | Nessuno |
| 1795 | `CollatzMasterArchitecture.finitePositiveCycleExclusion_19` | theorem | 16363 | propext, Classical.choice, Quot.sound |
| 1796 | `CollatzMasterArchitecture.affine_countermodel_3_5_3_15` | theorem | 16369 | propext, Classical.choice, Quot.sound |
| 1797 | `CollatzMasterArchitecture.affine_countermodel_actual_orbit` | theorem | 16373 | propext, Classical.choice, Quot.sound |
| 1798 | `CollatzMasterArchitecture.affine_countermodel_actual_parameters` | theorem | 16377 | propext, Quot.sound |
| 1799 | `CollatzMasterArchitecture.affine_bound_sharp_witness` | theorem | 16383 | propext, Classical.choice, Quot.sound |
| 1800 | `CollatzMasterArchitecture.affine_bound_sharp_failure` | theorem | 16388 | propext, Classical.choice, Quot.sound |
| 1801 | `CollatzMasterArchitecture.denominator_19_ratio` | theorem | 16392 | propext, Classical.choice, Quot.sound |
| 1802 | `CollatzMasterArchitecture.denominator_19_ratio_has_negative_gap` | theorem | 16398 | propext, Classical.choice, Quot.sound |
| 1803 | `CollatzMasterArchitecture.cycleOdds_le_11_of_period_19` | theorem | 16403 | propext, Classical.choice, Quot.sound |
| 1804 | `CollatzMasterArchitecture.cycle_eq_sub` | theorem | 16417 | propext, Classical.choice, Quot.sound |
| 1805 | `CollatzMasterArchitecture.cycleCorrection_pos_of_cycleOdds_pos` | theorem | 16425 | propext, Classical.choice, Quot.sound |
| 1806 | `CollatzMasterArchitecture.three_pow_lt_two_pow_of_cycle` | theorem | 16438 | propext, Classical.choice, Quot.sound |
| 1807 | `CollatzMasterArchitecture.cycleCorrection_bound` | theorem | 16453 | propext, Classical.choice, Quot.sound |
| 1808 | `CollatzMasterArchitecture.logGap` | def | 16471 | propext, Classical.choice, Quot.sound |
| 1809 | `CollatzMasterArchitecture.SharpLinearUpper` | def | 16475 | propext, Classical.choice, Quot.sound |
| 1810 | `CollatzMasterArchitecture.exponent_lt_of_three_pow_lt_two_pow` | theorem | 16479 | propext, Quot.sound |
| 1811 | `CollatzMasterArchitecture.cycle_equation_real` | theorem | 16487 | propext, Classical.choice, Quot.sound |
| 1812 | `CollatzMasterArchitecture.correction_bound_real` | theorem | 16498 | propext, Classical.choice, Quot.sound |
| 1813 | `CollatzMasterArchitecture.scaled_gap_bound` | theorem | 16507 | propext, Classical.choice, Quot.sound |
| 1814 | `CollatzMasterArchitecture.normalized_gap_le` | theorem | 16518 | propext, Classical.choice, Quot.sound |
| 1815 | `CollatzMasterArchitecture.logGap_eq_log_ratio` | theorem | 16530 | propext, Classical.choice, Quot.sound |
| 1816 | `CollatzMasterArchitecture.logGap_lt_linear` | theorem | 16536 | propext, Classical.choice, Quot.sound |
| 1817 | `CollatzMasterArchitecture.logGap_lt_sharpLinearUpper` | theorem | 16564 | propext, Classical.choice, Quot.sound |
| 1818 | `CollatzMasterArchitecture.EffectiveBakerLogLinearBound` | structure | 16583 | propext, Classical.choice, Quot.sound |
| 1819 | `CollatzMasterArchitecture.EffectiveBakerLogLinearTail` | def | 16593 | propext, Classical.choice, Quot.sound |
| 1820 | `CollatzMasterArchitecture.effectiveBakerLogLinearBound_of_tail` | theorem | 16599 | propext, Classical.choice, Quot.sound |
| 1821 | `CollatzMasterArchitecture.SameWitnessComparison` | def | 16606 | propext, Classical.choice, Quot.sound |
| 1822 | `CollatzMasterArchitecture.SharpCorrectionComparison` | def | 16611 | propext, Classical.choice, Quot.sound |
| 1823 | `CollatzMasterArchitecture.NontrivialLargeCycleData` | def | 16616 | Nessuno |
| 1824 | `CollatzMasterArchitecture.PositivePeriodicPoint` | def | 16620 | Nessuno |
| 1825 | `CollatzMasterArchitecture.OnlyTrivialPositiveCycles` | def | 16624 | Nessuno |
| 1826 | `CollatzMasterArchitecture.no_nontrivialLargeCycleData` | theorem | 16628 | propext, Classical.choice, Quot.sound |
| 1827 | `CollatzMasterArchitecture.onlyTrivialPositiveCycles_of_baker_and_sharpComparison` | theorem | 16652 | propext, Classical.choice, Quot.sound |
| 1828 | `CollatzMasterArchitecture.ResidualLargeCycleData` | def | 16670 | Nessuno |
| 1829 | `CollatzMasterArchitecture.no_residualLargeCycleData` | theorem | 16674 | propext, Classical.choice, Quot.sound |
| 1830 | `CollatzMasterArchitecture.onlyTrivialPositiveCycles_of_baker_residualComparison_and_oneOdd` | theorem | 16699 | propext, Classical.choice, Quot.sound |
| 1831 | `CollatzMasterArchitecture.oddBit` | def | 16720 | Nessuno |
| 1832 | `CollatzMasterArchitecture.oddCount` | def | 16723 | propext, Classical.choice, Quot.sound |
| 1833 | `CollatzMasterArchitecture.cesaroMean` | def | 16727 | propext, Classical.choice, Quot.sound |
| 1834 | `CollatzMasterArchitecture.thetaCrit` | def | 16731 | propext, Classical.choice, Quot.sound |
| 1835 | `CollatzMasterArchitecture.HasOddFrequencyLimSupBelow` | def | 16734 | propext, Classical.choice, Quot.sound |
| 1836 | `CollatzMasterArchitecture.DiophantineFinitePrefixRigidity` | structure | 16738 | propext, Classical.choice, Quot.sound |
| 1837 | `CollatzMasterArchitecture.LyapunovDescentHypothesis` | def | 16742 | propext, Classical.choice, Quot.sound |
| 1838 | `CollatzMasterArchitecture.BoundedOrbit` | def | 16747 | Nessuno |
| 1839 | `CollatzMasterArchitecture.EveryPositiveOrbitBounded` | def | 16751 | Nessuno |
| 1840 | `CollatzMasterArchitecture.GlobalOrbitBounded` | def | 16755 | Nessuno |
| 1841 | `CollatzMasterArchitecture.StrictDescent` | def | 16758 | Nessuno |
| 1842 | `CollatzMasterArchitecture.ReachesOne` | def | 16762 | Nessuno |
| 1843 | `CollatzMasterArchitecture.AcceleratedCollatzConjecture` | def | 16766 | Nessuno |
| 1844 | `CollatzMasterArchitecture.iterate_pos` | theorem | 16770 | propext, Quot.sound |
| 1845 | `CollatzMasterArchitecture.acceleratedStep_pos` | theorem | 16779 | propext, Classical.choice, Quot.sound |
| 1846 | `CollatzMasterArchitecture.acceleratedStep_one` | theorem | 16785 | propext |
| 1847 | `CollatzMasterArchitecture.acceleratedStep_two` | theorem | 16788 | propext |
| 1848 | `CollatzMasterArchitecture.reachesOne_of_strictDescent` | theorem | 16792 | propext, Quot.sound |
| 1849 | `CollatzMasterArchitecture.acceleratedCollatz_of_rigidity_and_lyapunov` | theorem | 16811 | propext, Classical.choice, Quot.sound |
| 1850 | `CollatzMasterArchitecture.exists_lt_iterate_eq_of_boundedOrbit` | theorem | 16823 | propext, Classical.choice, Quot.sound |
| 1851 | `CollatzMasterArchitecture.boundedOrbit_meets_positive_period` | theorem | 16832 | propext, Classical.choice, Quot.sound |
| 1852 | `CollatzMasterArchitecture.boundedOrbit_of_period` | theorem | 16841 | propext, Classical.choice, Quot.sound |
| 1853 | `CollatzMasterArchitecture.accelerated_one_bounded` | theorem | 16851 | propext, Classical.choice, Quot.sound |
| 1854 | `CollatzMasterArchitecture.boundedOrbit_of_strictDescent` | theorem | 16856 | propext, Classical.choice, Quot.sound |
| 1855 | `CollatzMasterArchitecture.strictDescent_of_rigidity_and_lyapunov` | theorem | 16880 | propext, Classical.choice, Quot.sound |
| 1856 | `CollatzMasterArchitecture.globalOrbitBounded_of_rigidity_and_lyapunov` | theorem | 16888 | propext, Classical.choice, Quot.sound |
| 1857 | `CollatzMasterArchitecture.reachesOne_of_boundedOrbit` | theorem | 16896 | propext, Classical.choice, Quot.sound |
| 1858 | `CollatzMasterArchitecture.acceleratedCollatz_of_bounded_and_cycles` | theorem | 16910 | propext, Classical.choice, Quot.sound |
| 1859 | `CollatzMasterArchitecture.DiophantineAndDescentFrontier` | structure | 16921 | propext, Classical.choice, Quot.sound |
| 1860 | `CollatzMasterArchitecture.collatz_of_diophantine_and_descent_frontier` | theorem | 16933 | propext, Classical.choice, Quot.sound |
| 1861 | `CollatzMasterArchitecture.collatz_of_diophantine_and_descent_frontier_residual` | theorem | 16945 | propext, Classical.choice, Quot.sound |
| 1862 | `CollatzMasterArchitecture.collatz_of_frontier_package` | theorem | 16960 | propext, Classical.choice, Quot.sound |
| 1863 | `CollatzMasterArchitecture.collatz_of_diophantine_and_descent_frontier_proved_finite` | theorem | 16968 | propext, Classical.choice, Quot.sound |
| 1864 | `CollatzMasterFrontier.DiophantineCycleFrontier` | def | 16993 | propext, Classical.choice, Quot.sound |
| 1865 | `CollatzMasterFrontier.LyapunovFrontier` | def | 16998 | propext, Classical.choice, Quot.sound |
| 1866 | `CollatzMasterFrontier.DiophantineDescentFrontier` | structure | 17002 | propext, Classical.choice, Quot.sound |
| 1867 | `CollatzMasterFrontier.arch_acceleratedStep_eq` | theorem | 17007 | Quot.sound |
| 1868 | `CollatzMasterFrontier.arch_acceleratedOrbit_eq` | theorem | 17013 | Quot.sound |
| 1869 | `CollatzMasterFrontier.collatz_of_diophantine_and_descent_frontier` | theorem | 17020 | propext, Classical.choice, Quot.sound |
| 1870 | `CollatzMasterFrontier.accelerated_of_legacy_rigidity_and_lyapunov` | theorem | 17036 | propext, Classical.choice, Quot.sound |
| 1871 | `CollatzMaster.TerrasDensityClaim` | abbrev | 17062 | propext, Classical.choice, Quot.sound |
| 1872 | `CollatzMaster.KorecDensityClaim` | abbrev | 17069 | propext, Classical.choice, Quot.sound |
| 1873 | `CollatzMaster.BoehmSontacchiClaim` | abbrev | 17074 | propext |
| 1874 | `CollatzMaster.ConstructivePigeonholeClaim` | abbrev | 17081 | propext |
| 1875 | `CollatzMaster.LegendreClaim` | abbrev | 17089 | propext, Classical.choice, Quot.sound |
| 1876 | `CollatzMaster.SmallPeriod19Claim` | abbrev | 17094 | Nessuno |
| 1877 | `CollatzMaster.MasterEquivalencesClaim` | abbrev | 17099 | propext, Quot.sound |
| 1878 | `CollatzMaster.DeltaZFC_Collatz_Hierarchy` | structure | 17107 | propext, Classical.choice, Quot.sound |
| 1879 | `CollatzMaster.deltaZFC_collatz_hierarchy` | def | 17125 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
