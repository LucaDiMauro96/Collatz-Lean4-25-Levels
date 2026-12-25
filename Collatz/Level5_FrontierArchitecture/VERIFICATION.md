# Verifica del Livello 5

## Esito

**Modulo autonomo compilato e gate Siege `PROVED #11`.** Sono verificate riduzioni architetturali e di supporto, non
la congettura di Collatz incondizionata. I sorgenti dei Livelli 1–4 non sono stati modificati.

Toolchain: Lean `4.33.1`, Mathlib del progetto. Il modulo ha il solo `import Mathlib`.

SHA-256 del modulo verificato:

```text
0a8032333425bd094bb6038500027e01c5ec5d95120d4d1de768506048452b69  CollatzFrontierReduction.lean
```

Gli hash di sorgenti, script e manifest sono in `checks/SHA256SUMS`.

## 1. Compilazione

| Comando | Esito | Log |
|---|---:|---|
| `lake env lean Collatz/Level5_FrontierArchitecture/CollatzFrontierReduction.lean` | `0`, log vuoto | `checks/build-final.log` |
| `lake build Collatz` | `0`, **8711 job** | `checks/lake-collatz-final.log` |
| `lake build` | `0`, **8723 job** | `checks/lake-full-final.log` |
| `lake env lean Collatz/Level5_FrontierArchitecture/checks/Axioms.lean` | `0` | `checks/axioms.log` |

La build completa non contiene `warning:` o `error:`. Nel modulo non compaiono `sorry`, `admit`, `native_decide`,
`opaque` o dichiarazioni `axiom`.

## 2. Copertura delle dichiarazioni e assiomi

Generazione e controllo:

```bash
python3 Collatz/Level5_FrontierArchitecture/work/generate_axioms.py
lake env lean Collatz/Level5_FrontierArchitecture/checks/Axioms.lean
python3 Collatz/Level5_FrontierArchitecture/work/check_axioms.py
```

Risultato:

```text
PASS: 345/345 named public declaration reports
PASS: only standard axioms: Classical.choice, Quot.sound, propext
PASS: 3 private declarations also checked by the module build
```

Le 345 voci comprendono 230 `theorem`, 86 `def`, 17 `abbrev`, 6 `lemma` e 6 `structure`. I tre lemmi `private`
sono verificati dal build e dalle dipendenze pubbliche. Non compare `sorryAx` o alcun assioma custom.

Il parser elimina i commenti Lean annidati prima di cercare le dichiarazioni e include quelle precedute da
attributi `@[simp]` o `@[ext]`. La tabella completa è nella sezione 7; l'output grezzo è `checks/axioms.log` e il
manifest è `checks/declarations.json`.

## 3. Test indipendenti

Comando:

```bash
python3 Collatz/Level5_FrontierArchitecture/work/finite_tests.py
```

Esito `0`, tutti `PASS`; log `checks/finite-tests.log`, riepilogo `checks/finite-tests-summary.json`.

| Copertura | Controlli |
|---|---:|
| Dinamica del passo per `0 ≤ n < 256` | 256 |
| Bound `x < 2^L`, `Nat.size`, finestra `testBit` | 2.560 |
| Stabilizzazione dei residui | 2.560 |
| Collisioni esplicite con `i+p ≤ 2^L` | 16 |
| Finestre non limitate del successor | 9 |

Gli anchor includono `0,1,3,5,9`, uguaglianza di overflow e supporto vuoto di zero. I test sono finiti e non
vengono promossi a una prova globale di convergenza o di rango.

## 4. Revisione Ultramath e fonti

Lo swarm `smxxf6tvu`, otto membri `moonshotai/kimi-k3.1-pro`, è terminato **solved**. Tutti i report sono stati
accettati dopo lettura e ricompilazione personale:

- A: dinamica `Nat.size`, 11 report standard;
- B: bounded support/cassetto, 18 report standard;
- C: raffinata e riduzioni, 19 report standard;
- D: periodico e rango, 21 report standard;
- E: contromodelli, 12 report standard;
- F: architettura L6/L7, 10 report standard;
- G: audit indipendente, 25 report standard;
- H: roadmap e 23 URL primari, static check e metadati documentati.

`ROADMAP_L6_L7.md` e `SOURCE_AUDIT.md` distinguono risultati di letteratura [L], prove Lean [P], chiusure
condizionate [C], ipotesi [H] e controesempi [X]. Le limitazioni d'accesso alle fonti originali sono esplicite.

## 5. Controlli Siege

Sono registrati:

- `checks/11-read.md`: lettura `self`, non indipendente;
- `checks/11-compute.md`: ricomputazione finita;
- `checks/11-lean.md`: build e assiomi;
- `checks/11-model.md`: componenti, audit e fonti da altri modelli.

Il comando

```bash
python3 .skill/siege-workflow/scripts/ledger.py gate Collatz/Level5_FrontierArchitecture
```

restituisce:

```text
PROVED #11. The argument was checked by: lean, model.
  self: PASS: lettura della copia pulita, quantificatori, zero/overflow/bound stretto, testimone condiviso e confini aperti; nessun gap trovato
  compute: PASS: 256 step, 2560 finestre, 2560 stabilizzazioni, 16 collisioni con i+p≤2^L e 9 controlli successor
  lean: PASS: build diretta zero warning, Collatz 8711 job, completa 8723 job, 345/345 report standard piu' tre private
  model: PASS: otto direzioni Ultramath accettate dopo ricompilazione personale; componenti, audit e fonti verificati
```

## 6. Limiti e controlli non rivendicati

- `DiophantineFinitePrefixRigidity`, `LyapunovDescentHypothesis` e `OnlyTrivialPositiveCycles` restano [H]; nessun
  abitante viene costruito. `Level7` segue soltanto dal pacchetto `Level6`.
- La vecchia frequenza binaria zero non implica rigidità accelerata; bassa frequenza e cicli banali non implicano
  discesa; `liminf` basso non implica `limsup` basso.
- La stabilizzazione non fornisce un rango uniforme. `no_heightFreeRank` vale per correzioni arbitrarie; per una
  famiglia finita si usa `Finset.sup`; per un singolo `n` si richiede `n < 2^L`.
- Candidati affini razionali non sono automaticamente cicli naturali: `1/5`, `-1` e dati `C` arbitrari lo mostrano.
- Convergenza globale implica Lyapunov e cicli banali, ma non rigidità; questa necessità non può essere usata
  circolarmente per dimostrare convergenza.
- Terras/Korec/Tao restano risultati di densità; Lagarias su `ℤ₂` non trasferisce agli interi; Baker/Rhin richiede
  il reverse correction bound per lo stesso testimone.
- I wrapper scritti dal coordinatore non hanno una seconda revisione indipendente completa: sono coperti dal
  kernel, dalla lettura `self` e dall'audit incrociato m7.
- La riproducibilità del modulo e dell'audit è verificata per idempotenza di rigenerazione e hash.

## 7. Tabella completa `#print axioms`

Ogni riga riporta una dichiarazione pubblica del modulo e gli assiomi mostrati dal comando reale `#print axioms`.
“Nessuno” significa `does not depend on any axioms`.

| # | Dichiarazione | Assiomi |
|---:|---|---|
| 1 | `CollatzLevel5BitLength.bitLength` | propext, Quot.sound |
| 2 | `CollatzLevel5BitLength.acceleratedStep` | Nessuno |
| 3 | `CollatzLevel5BitLength.two_mul_acceleratedStep_of_even` | propext, Quot.sound |
| 4 | `CollatzLevel5BitLength.two_mul_acceleratedStep_of_odd` | propext, Quot.sound |
| 5 | `CollatzLevel5BitLength.size_acceleratedStep_of_even` | propext, Classical.choice, Quot.sound |
| 6 | `CollatzLevel5BitLength.lt_acceleratedStep_of_odd` | propext, Quot.sound |
| 7 | `CollatzLevel5BitLength.size_acceleratedStep_bounds_of_odd_pos` | propext, Classical.choice, Quot.sound |
| 8 | `CollatzLevel5BitLength.size_acceleratedStep_eq_or_eq_add_one_of_odd_pos` | propext, Classical.choice, Quot.sound |
| 9 | `CollatzLevel5BitLength.size_acceleratedStep_eq_add_one_iff_of_odd_pos` | propext, Classical.choice, Quot.sound |
| 10 | `CollatzLevel5BitLength.size_acceleratedStep_eq_iff_of_odd_pos` | propext, Classical.choice, Quot.sound |
| 11 | `CollatzLevel5BitLength.size_acceleratedStep_cases_of_odd_pos` | propext, Classical.choice, Quot.sound |
| 12 | `CollatzLevel5BitLength.test_zero` | propext, Quot.sound |
| 13 | `CollatzLevel5BitLength.test_one` | propext, Quot.sound |
| 14 | `CollatzLevel5BitLength.test_three` | propext, Quot.sound |
| 15 | `CollatzLevel5BitLength.test_five` | propext, Quot.sound |
| 16 | `CollatzLevel5BitLength.test_nine` | propext, Quot.sound |
| 17 | `CollatzLevel5Bounded.acceleratedStep` | Nessuno |
| 18 | `CollatzLevel5Bounded.acceleratedOrbit` | Nessuno |
| 19 | `CollatzLevel5Bounded.acceleratedOrbit_zero` | Nessuno |
| 20 | `CollatzLevel5Bounded.acceleratedStep_zero` | propext |
| 21 | `CollatzLevel5Bounded.acceleratedOrbit_zero_start` | propext |
| 22 | `CollatzLevel5Bounded.OrbitBounded` | Nessuno |
| 23 | `CollatzLevel5Bounded.PowerBounded` | propext |
| 24 | `CollatzLevel5Bounded.SizeBounded` | propext, Quot.sound |
| 25 | `CollatzLevel5Bounded.FiniteBitSupport` | propext |
| 26 | `CollatzLevel5Bounded.size_le_iff_lt_twoPow` | propext, Classical.choice, Quot.sound |
| 27 | `CollatzLevel5Bounded.lt_twoPow_iff_testBit_window` | propext, Quot.sound |
| 28 | `CollatzLevel5Bounded.size_le_iff_testBit_window` | propext, Classical.choice, Quot.sound |
| 29 | `CollatzLevel5Bounded.powerBounded_iff_sizeBounded` | propext, Classical.choice, Quot.sound |
| 30 | `CollatzLevel5Bounded.powerBounded_iff_finiteBitSupport` | propext, Quot.sound |
| 31 | `CollatzLevel5Bounded.orbitBounded_iff_powerBounded` | propext, Quot.sound |
| 32 | `CollatzLevel5Bounded.orbitBounded_iff_sizeBounded` | propext, Classical.choice, Quot.sound |
| 33 | `CollatzLevel5Bounded.orbitBounded_iff_finiteBitSupport` | propext, Quot.sound |
| 34 | `CollatzLevel5Bounded.sizeBounded_iff_finiteBitSupport` | propext, Classical.choice, Quot.sound |
| 35 | `CollatzLevel5Bounded.zero_powerBounded` | propext, Classical.choice, Quot.sound |
| 36 | `CollatzLevel5Bounded.zero_orbitBounded` | propext, Classical.choice, Quot.sound |
| 37 | `CollatzLevel5Bounded.zero_sizeBounded` | propext, Classical.choice, Quot.sound |
| 38 | `CollatzLevel5Bounded.zero_finiteBitSupport` | propext, Classical.choice, Quot.sound |
| 39 | `CollatzLevel5Bounded.orbit_eq_zero_of_lt_twoPow_zero` | propext, Classical.choice, Quot.sound |
| 40 | `CollatzLevel5Bounded.orbit_one_eq_zero_of_lt_twoPow_zero` | propext, Classical.choice, Quot.sound |
| 41 | `CollatzLevel5Bounded.exists_fin_orbit_collision` | propext, Classical.choice, Quot.sound |
| 42 | `CollatzLevel5Bounded.exists_lt_orbit_eq_of_powerBounded` | propext, Classical.choice, Quot.sound |
| 43 | `CollatzLevel5Bounded.exists_positive_period_of_powerBounded` | propext, Classical.choice, Quot.sound |
| 44 | `CollatzLevel5Bounded.exists_positive_period_of_orbitBounded` | propext, Classical.choice, Quot.sound |
| 45 | `CollatzLevel5Bounded.zero_witness_of_positive_period_bound` | propext, Classical.choice, Quot.sound |
| 46 | `CollatzLevel5Coherent.Coherent2AdicInt` | propext, Quot.sound |
| 47 | `CollatzLevel5Coherent.natTo2Adic` | propext, Quot.sound |
| 48 | `CollatzLevel5Coherent.natTo2Adic_residue` | propext, Quot.sound |
| 49 | `CollatzLevel5Coherent.StabilizesFrom` | propext, Quot.sound |
| 50 | `CollatzLevel5Coherent.HighBitStabilization` | propext, Quot.sound |
| 51 | `CollatzLevel5Coherent.IsFinitaryProgram` | propext, Quot.sound |
| 52 | `CollatzLevel5Coherent.acceleratedOrbit` | Nessuno |
| 53 | `CollatzLevel5Coherent.stabilizesFrom_natTo2Adic_iff_lt_twoPow` | propext, Classical.choice, Quot.sound |
| 54 | `CollatzLevel5Coherent.isFinitaryProgram_natTo2Adic` | propext, Classical.choice, Quot.sound |
| 55 | `CollatzLevel5Coherent.stabilizesFrom_natTo2Adic_iff_testBit_window` | propext, Classical.choice, Quot.sound |
| 56 | `CollatzLevel5Coherent.OrbitHighBitStabilization` | propext, Quot.sound |
| 57 | `CollatzLevel5Coherent.orbitBounded_iff_orbitHighBitStabilization` | propext, Classical.choice, Quot.sound |
| 58 | `CollatzLevel5Coherent.orbitHighBitStabilization_iff_finiteBitSupport` | propext, Classical.choice, Quot.sound |
| 59 | `CollatzLevel5Periodic.natResidue` | propext |
| 60 | `CollatzLevel5Periodic.StableFrom` | Nessuno |
| 61 | `CollatzLevel5Periodic.FinitaryStream` | Nessuno |
| 62 | `CollatzLevel5Periodic.natResidue_eq_self_of_lt` | propext |
| 63 | `CollatzLevel5Periodic.stableFrom_natResidue_iff` | propext, Classical.choice, Quot.sound |
| 64 | `CollatzLevel5Periodic.StableFrom.mono` | Nessuno |
| 65 | `CollatzLevel5Periodic.finitaryStream_natResidue` | propext, Classical.choice, Quot.sound |
| 66 | `CollatzLevel5Periodic.stableFrom_natResidue_zero_iff` | propext, Classical.choice, Quot.sound |
| 67 | `CollatzLevel5Periodic.stabilization_boundary_tests` | propext, Classical.choice, Quot.sound |
| 68 | `CollatzLevel5Periodic.finitaryStream_natResidue_iff` | propext, Classical.choice, Quot.sound |
| 69 | `CollatzLevel5Periodic.PositivePeriodicPoint` | Nessuno |
| 70 | `CollatzLevel5Periodic.NontrivialPositivePeriodic` | Nessuno |
| 71 | `CollatzLevel5Periodic.OnlyTrivialPositiveCycles` | Nessuno |
| 72 | `CollatzLevel5Periodic.FinitaryNaturalCycleExclusion` | propext |
| 73 | `CollatzLevel5Periodic.finitaryNaturalCycleExclusion_iff_onlyTrivialPositiveCycles` | propext, Classical.choice, Quot.sound |
| 74 | `CollatzLevel5Periodic.finitaryStream_of_positivePeriodicPoint` | propext, Classical.choice, Quot.sound |
| 75 | `CollatzLevel5Periodic.exists_uniform_stableFrom_of_fintype` | propext, Classical.choice, Quot.sound |
| 76 | `CollatzLevel5Periodic.acceleratedStep` | Nessuno |
| 77 | `CollatzLevel5Periodic.NontrivialPeriodicPoint` | Nessuno |
| 78 | `CollatzLevel5Periodic.zero_nontrivialPeriodicPoint` | propext, Quot.sound |
| 79 | `CollatzLevel5Periodic.accelerated_one_positivePeriodicPoint` | propext, Classical.choice, Quot.sound |
| 80 | `CollatzLevel5Periodic.accelerated_two_positivePeriodicPoint` | propext, Classical.choice, Quot.sound |
| 81 | `CollatzLevel5Periodic.accelerated_trivial_cycles_are_finitary` | propext, Classical.choice, Quot.sound |
| 82 | `CollatzLevel5Periodic.periodicLambda` | propext |
| 83 | `CollatzLevel5Periodic.periodicAffineMap` | propext, Classical.choice, Quot.sound |
| 84 | `CollatzLevel5Periodic.periodicAffineMap_fixed_iff_cycleEquation` | propext, Classical.choice, Quot.sound |
| 85 | `CollatzLevel5Periodic.PositiveNaturalCycleEquation` | propext |
| 86 | `CollatzLevel5Periodic.PositiveNaturalAffineFixed` | propext, Classical.choice, Quot.sound |
| 87 | `CollatzLevel5Periodic.positiveNaturalAffineFixed_iff_cycleEquation` | propext, Classical.choice, Quot.sound |
| 88 | `CollatzLevel5Periodic.positiveNaturalCycleEquation_iff_lambda_dvd_and_correction_pos` | propext, Classical.choice, Quot.sound |
| 89 | `CollatzLevel5Periodic.PositivePeriodicData` | Nessuno |
| 90 | `CollatzLevel5Periodic.positiveNaturalAffineFixed_iff_lambda_dvd` | propext, Classical.choice, Quot.sound |
| 91 | `CollatzLevel5Periodic.positive_rational_affine_fixed_can_be_spurious` | propext, Classical.choice, Quot.sound |
| 92 | `CollatzLevel5Periodic.negative_lambda_affine_fixed_is_not_positive` | propext, Classical.choice, Quot.sound |
| 93 | `CollatzLevel5Periodic.PositiveCycleEquationData` | propext |
| 94 | `CollatzLevel5Periodic.HeightFreeRank` | propext |
| 95 | `CollatzLevel5Periodic.no_heightFreeRank` | propext, Classical.choice, Quot.sound |
| 96 | `CollatzLevel5Periodic.stableFrom_of_height_bound` | propext, Classical.choice, Quot.sound |
| 97 | `CollatzFrontierReduction.acceleratedStep` | Nessuno |
| 98 | `CollatzFrontierReduction.acceleratedOrbit` | Nessuno |
| 99 | `CollatzFrontierReduction.acceleratedOrbit_zero` | Nessuno |
| 100 | `CollatzFrontierReduction.acceleratedOrbit_succ` | propext, Quot.sound |
| 101 | `CollatzFrontierReduction.oddBit` | Nessuno |
| 102 | `CollatzFrontierReduction.oddCount` | propext, Classical.choice, Quot.sound |
| 103 | `CollatzFrontierReduction.cesaroMean` | propext, Classical.choice, Quot.sound |
| 104 | `CollatzFrontierReduction.thetaCrit` | propext, Classical.choice, Quot.sound |
| 105 | `CollatzFrontierReduction.HasOddFrequencyLimSupBelow` | propext, Classical.choice, Quot.sound |
| 106 | `CollatzFrontierReduction.DiophantineFinitePrefixRigidity` | propext, Classical.choice, Quot.sound |
| 107 | `CollatzFrontierReduction.LyapunovDescentHypothesis` | propext, Classical.choice, Quot.sound |
| 108 | `CollatzFrontierReduction.BoundedOrbit` | Nessuno |
| 109 | `CollatzFrontierReduction.EveryPositiveOrbitBounded` | Nessuno |
| 110 | `CollatzFrontierReduction.ReachesOne` | Nessuno |
| 111 | `CollatzFrontierReduction.PositivePeriodicPoint` | Nessuno |
| 112 | `CollatzFrontierReduction.OnlyTrivialPositiveCycles` | Nessuno |
| 113 | `CollatzFrontierReduction.StrictDescent` | Nessuno |
| 114 | `CollatzFrontierReduction.iterate_pos` | propext, Quot.sound |
| 115 | `CollatzFrontierReduction.exists_lt_iterate_eq_of_boundedOrbit` | propext, Classical.choice, Quot.sound |
| 116 | `CollatzFrontierReduction.boundedOrbit_meets_positive_period` | propext, Classical.choice, Quot.sound |
| 117 | `CollatzFrontierReduction.reachesOne_of_boundedOrbit` | propext, Classical.choice, Quot.sound |
| 118 | `CollatzFrontierReduction.boundedOrbit_of_period` | propext, Classical.choice, Quot.sound |
| 119 | `CollatzFrontierReduction.boundedOrbit_of_reaches_bounded` | propext, Classical.choice, Quot.sound |
| 120 | `CollatzFrontierReduction.acceleratedStep_pos` | propext, Classical.choice, Quot.sound |
| 121 | `CollatzFrontierReduction.acceleratedStep_zero` | propext |
| 122 | `CollatzFrontierReduction.acceleratedStep_one` | propext |
| 123 | `CollatzFrontierReduction.acceleratedStep_two` | propext |
| 124 | `CollatzFrontierReduction.acceleratedOrbit_pos` | propext, Classical.choice, Quot.sound |
| 125 | `CollatzFrontierReduction.acceleratedOrbit_zero_start` | propext |
| 126 | `CollatzFrontierReduction.positivePeriodicPoint_one` | propext, Classical.choice, Quot.sound |
| 127 | `CollatzFrontierReduction.positivePeriodicPoint_two` | propext, Classical.choice, Quot.sound |
| 128 | `CollatzFrontierReduction.accelerated_one_bounded` | propext, Classical.choice, Quot.sound |
| 129 | `CollatzFrontierReduction.boundedOrbit_of_reachesOne` | propext, Classical.choice, Quot.sound |
| 130 | `CollatzFrontierReduction.boundedOrbit_of_strictDescent` | propext, Classical.choice, Quot.sound |
| 131 | `CollatzFrontierReduction.collatz_bounded_of_strictDescent` | propext, Classical.choice, Quot.sound |
| 132 | `CollatzFrontierReduction.strictDescent_of_rigidity_and_lyapunov` | propext, Classical.choice, Quot.sound |
| 133 | `CollatzFrontierReduction.collatz_bounded_of_diophantine_rigidity_and_descent` | propext, Classical.choice, Quot.sound |
| 134 | `CollatzFrontierReduction.reachesOne_of_bounded_positive_orbits` | propext, Classical.choice, Quot.sound |
| 135 | `CollatzFrontierReduction.Level6` | propext, Classical.choice, Quot.sound |
| 136 | `CollatzFrontierReduction.Level7` | Nessuno |
| 137 | `CollatzFrontierReduction.level6_bounded` | propext, Classical.choice, Quot.sound |
| 138 | `CollatzFrontierReduction.everyPositiveBounded_iff_level7` | propext, Classical.choice, Quot.sound |
| 139 | `CollatzFrontierReduction.level6_implies_level7` | propext, Classical.choice, Quot.sound |
| 140 | `CollatzFrontierReduction.level7_of_rigidity_and_lyapunov_and_cycles` | propext, Classical.choice, Quot.sound |
| 141 | `CollatzFrontierReduction.reachesOne_one` | Nessuno |
| 142 | `CollatzFrontierReduction.reachesOne_two` | propext |
| 143 | `CollatzFrontierReduction.zero_never_reachesOne` | propext |
| 144 | `CollatzFrontierReduction.oddCountOn` | propext, Classical.choice, Quot.sound |
| 145 | `CollatzFrontierReduction.cesaroMeanOn` | propext, Classical.choice, Quot.sound |
| 146 | `CollatzFrontierReduction.HasOddFrequencyLimSupBelowOn` | propext, Classical.choice, Quot.sound |
| 147 | `CollatzFrontierReduction.HasPositiveTimeDescent` | Nessuno |
| 148 | `CollatzFrontierReduction.NontrivialPositivePeriodicPoint` | Nessuno |
| 149 | `CollatzFrontierReduction.onlyTrivialPositiveCycles_iff_no_nontrivial` | Nessuno |
| 150 | `CollatzFrontierReduction.RefinedFinitaryCarryObstruction` | propext, Classical.choice, Quot.sound |
| 151 | `CollatzFrontierReduction.refinedCarry_iff_rigidity_and_cycles` | propext, Classical.choice, Quot.sound |
| 152 | `CollatzFrontierReduction.refinedCarry_rigidity_projection` | propext, Classical.choice, Quot.sound |
| 153 | `CollatzFrontierReduction.refinedCarry_cycle_projection` | propext, Classical.choice, Quot.sound |
| 154 | `CollatzFrontierReduction.refinedCarry_of_rigidity_and_cycles` | propext, Classical.choice, Quot.sound |
| 155 | `CollatzFrontierReduction.refinedCarry_iff_rigidity_and_no_nontrivial_cycles` | propext, Classical.choice, Quot.sound |
| 156 | `CollatzFrontierReduction.RefinedCarryLyapunovInput` | propext, Classical.choice, Quot.sound |
| 157 | `CollatzFrontierReduction.refinedCarry_and_lyapunov_iff_input` | propext, Classical.choice, Quot.sound |
| 158 | `CollatzFrontierReduction.RefinedCarryDescentBridge` | propext, Classical.choice, Quot.sound |
| 159 | `CollatzFrontierReduction.RefinedFinitaryCarryObstructionOn` | propext, Classical.choice, Quot.sound |
| 160 | `CollatzFrontierReduction.LyapunovDescentHypothesisOn` | propext, Classical.choice, Quot.sound |
| 161 | `CollatzFrontierReduction.refinedCarryOn_accelerated_iff` | propext, Classical.choice, Quot.sound |
| 162 | `CollatzFrontierReduction.lyapunovOn_accelerated_iff` | propext, Classical.choice, Quot.sound |
| 163 | `CollatzFrontierReduction.refinedCarryLyapunovInput_iff_level6` | propext, Classical.choice, Quot.sound |
| 164 | `CollatzFrontierReduction.strictDescent_of_refinedCarry_and_lyapunov` | propext, Classical.choice, Quot.sound |
| 165 | `CollatzFrontierReduction.collatz_bounded_of_refinedCarry_and_lyapunov` | propext, Classical.choice, Quot.sound |
| 166 | `CollatzFrontierReduction.reachesOne_of_refinedCarry_and_lyapunov` | propext, Classical.choice, Quot.sound |
| 167 | `CollatzFrontierReduction.reachesOne_of_refinedCarryLyapunovInput` | propext, Classical.choice, Quot.sound |
| 168 | `CollatzFrontierReduction.reachesOne_of_refinedCarry_and_descentBridge` | propext, Classical.choice, Quot.sound |
| 169 | `CollatzFrontierReduction.reachesOne_iff_bounded_of_refinedCarry` | propext, Classical.choice, Quot.sound |
| 170 | `CollatzFrontierReduction.accelerated_orbit_one_eq_one_or_two` | propext, Quot.sound |
| 171 | `CollatzFrontierReduction.lyapunov_of_reachesOne` | propext, Classical.choice, Quot.sound |
| 172 | `CollatzFrontierReduction.onlyTrivialPositiveCycles_of_reachesOne` | propext, Quot.sound |
| 173 | `CollatzFrontierReduction.reachesOne_iff_bounded_and_cycles` | propext, Classical.choice, Quot.sound |
| 174 | `CollatzFrontierReduction.zero_is_nontrivial_periodic_without_positivity` | propext, Classical.choice, Quot.sound |
| 175 | `CollatzFrontierReduction.skipTwoDynamics` | Nessuno |
| 176 | `CollatzFrontierReduction.iterate_skipTwoDynamics` | propext, Quot.sound |
| 177 | `CollatzFrontierReduction.skipTwoDynamics_parity` | propext, Quot.sound |
| 178 | `CollatzFrontierReduction.skipTwoDynamics_onlyTrivialPositiveCycles` | propext, Quot.sound |
| 179 | `CollatzFrontierReduction.skipTwoDynamics_no_descent` | propext, Quot.sound |
| 180 | `CollatzFrontierReduction.skipTwoDynamics_oddCount_two` | propext, Classical.choice, Quot.sound |
| 181 | `CollatzFrontierReduction.skipTwoDynamics_cesaroMean_two` | propext, Classical.choice, Quot.sound |
| 182 | `CollatzFrontierReduction.skipTwoDynamics_limsup_two` | propext, Classical.choice, Quot.sound |
| 183 | `CollatzFrontierReduction.thetaCrit_pos` | propext, Classical.choice, Quot.sound |
| 184 | `CollatzFrontierReduction.skipTwoDynamics_low_frequency_two` | propext, Classical.choice, Quot.sound |
| 185 | `CollatzFrontierReduction.low_frequency_and_cycle_exclusion_do_not_imply_descent` | propext, Classical.choice, Quot.sound |
| 186 | `CollatzFrontierReduction.doubleShiftDynamics` | Nessuno |
| 187 | `CollatzFrontierReduction.le_iterate_doubleShiftDynamics` | propext, Quot.sound |
| 188 | `CollatzFrontierReduction.doubleShiftDynamics_onlyTrivialPositiveCycles` | propext, Quot.sound |
| 189 | `CollatzFrontierReduction.doubleShiftDynamics_no_descent` | propext, Quot.sound |
| 190 | `CollatzFrontierReduction.doubleShiftDynamics_iterate_even` | propext, Quot.sound |
| 191 | `CollatzFrontierReduction.doubleShiftDynamics_oddCount_of_pos` | propext, Classical.choice, Quot.sound |
| 192 | `CollatzFrontierReduction.doubleShiftDynamics_cesaroMean_of_pos` | propext, Classical.choice, Quot.sound |
| 193 | `CollatzFrontierReduction.doubleShiftDynamics_tendsto_zero` | propext, Classical.choice, Quot.sound |
| 194 | `CollatzFrontierReduction.doubleShiftDynamics_limsup_zero` | propext, Classical.choice, Quot.sound |
| 195 | `CollatzFrontierReduction.doubleShiftDynamics_refinedCarry` | propext, Classical.choice, Quot.sound |
| 196 | `CollatzFrontierReduction.doubleShiftDynamics_not_lyapunov` | propext, Classical.choice, Quot.sound |
| 197 | `CollatzFrontierReduction.refinedCarry_does_not_supply_lyapunov_in_general` | propext, Classical.choice, Quot.sound |
| 198 | `CollatzFrontierReduction.thetaCrit_lt_one` | propext, Classical.choice, Quot.sound |
| 199 | `CollatzFrontierReduction.skipTwoDynamics_oddCount_one` | propext, Classical.choice, Quot.sound |
| 200 | `CollatzFrontierReduction.skipTwoDynamics_cesaroMean_one_of_pos` | propext, Classical.choice, Quot.sound |
| 201 | `CollatzFrontierReduction.skipTwoDynamics_tendsto_one` | propext, Classical.choice, Quot.sound |
| 202 | `CollatzFrontierReduction.skipTwoDynamics_limsup_one` | propext, Classical.choice, Quot.sound |
| 203 | `CollatzFrontierReduction.skipTwoDynamics_not_low_frequency_one` | propext, Classical.choice, Quot.sound |
| 204 | `CollatzFrontierReduction.binaryCount` | propext, Classical.choice, Quot.sound |
| 205 | `CollatzFrontierReduction.binaryCesaroMean` | propext, Classical.choice, Quot.sound |
| 206 | `CollatzFrontierReduction.HasBinaryFrequencyLimSupBelow` | propext, Classical.choice, Quot.sound |
| 207 | `CollatzFrontierReduction.binaryCount_one` | propext, Classical.choice, Quot.sound |
| 208 | `CollatzFrontierReduction.binaryCesaroMean_one_of_pos` | propext, Classical.choice, Quot.sound |
| 209 | `CollatzFrontierReduction.binaryCesaroMean_one_tendsto` | propext, Classical.choice, Quot.sound |
| 210 | `CollatzFrontierReduction.binaryCesaroMean_one_limsup` | propext, Classical.choice, Quot.sound |
| 211 | `CollatzFrontierReduction.binary_one_low_frequency` | propext, Classical.choice, Quot.sound |
| 212 | `CollatzFrontierReduction.binary_low_does_not_give_accelerated_low` | propext, Classical.choice, Quot.sound |
| 213 | `CollatzFrontierCountermodels.alternating` | propext, Classical.choice, Quot.sound |
| 214 | `CollatzFrontierCountermodels.alternating_nonneg` | propext, Classical.choice, Quot.sound |
| 215 | `CollatzFrontierCountermodels.alternating_le_one` | propext, Classical.choice, Quot.sound |
| 216 | `CollatzFrontierCountermodels.frequently_alternating_eq_one` | propext, Classical.choice, Quot.sound |
| 217 | `CollatzFrontierCountermodels.frequently_alternating_eq_zero` | propext, Classical.choice, Quot.sound |
| 218 | `CollatzFrontierCountermodels.liminf_alternating` | propext, Classical.choice, Quot.sound |
| 219 | `CollatzFrontierCountermodels.limsup_alternating` | propext, Classical.choice, Quot.sound |
| 220 | `CollatzFrontierCountermodels.thetaCrit` | propext, Classical.choice, Quot.sound |
| 221 | `CollatzFrontierCountermodels.thetaCrit_pos` | propext, Classical.choice, Quot.sound |
| 222 | `CollatzFrontierCountermodels.thetaCrit_lt_one` | propext, Classical.choice, Quot.sound |
| 223 | `CollatzFrontierCountermodels.low_liminf_does_not_imply_low_limsup` | propext, Classical.choice, Quot.sound |
| 224 | `CollatzFrontierCountermodels.prefixAverage` | propext, Classical.choice, Quot.sound |
| 225 | `CollatzFrontierCountermodels.tendsto_prefixAverage_of_periodic` | propext, Classical.choice, Quot.sound |
| 226 | `CollatzFrontierCountermodels.alternating_periodic` | propext, Classical.choice, Quot.sound |
| 227 | `CollatzFrontierCountermodels.alternating_sum_two` | propext, Classical.choice, Quot.sound |
| 228 | `CollatzFrontierCountermodels.alternating_tendsto_prefixAverage` | propext, Classical.choice, Quot.sound |
| 229 | `CollatzFrontierCountermodels.orbitOddReal` | propext, Classical.choice, Quot.sound |
| 230 | `CollatzFrontierCountermodels.HasOddFrequencyLimSupBelow` | propext, Classical.choice, Quot.sound |
| 231 | `CollatzFrontierCountermodels.HasFiniteDescent` | Nessuno |
| 232 | `CollatzFrontierCountermodels.OnlyTrivialPositiveCycles` | Nessuno |
| 233 | `CollatzFrontierCountermodels.successorDynamics` | Nessuno |
| 234 | `CollatzFrontierCountermodels.iterate_successorDynamics` | propext, Quot.sound |
| 235 | `CollatzFrontierCountermodels.successorOdd_periodic` | propext, Classical.choice, Quot.sound |
| 236 | `CollatzFrontierCountermodels.successorOdd_sum_two` | propext, Classical.choice, Quot.sound |
| 237 | `CollatzFrontierCountermodels.successorOdd_tendsto` | propext, Classical.choice, Quot.sound |
| 238 | `CollatzFrontierCountermodels.successorOdd_limsup` | propext, Classical.choice, Quot.sound |
| 239 | `CollatzFrontierCountermodels.half_lt_thetaCrit` | propext, Classical.choice, Quot.sound |
| 240 | `CollatzFrontierCountermodels.successorDynamics_low_frequency` | propext, Classical.choice, Quot.sound |
| 241 | `CollatzFrontierCountermodels.successorDynamics_no_descent` | propext, Quot.sound |
| 242 | `CollatzFrontierCountermodels.successorDynamics_onlyTrivialPositiveCycles` | propext, Classical.choice, Quot.sound |
| 243 | `CollatzFrontierCountermodels.low_frequency_and_cycle_exclusion_do_not_imply_descent` | propext, Classical.choice, Quot.sound |
| 244 | `CollatzFrontierCountermodels.acceleratedStep` | Nessuno |
| 245 | `CollatzFrontierCountermodels.acceleratedOrbit` | Nessuno |
| 246 | `CollatzFrontierCountermodels.acceleratedOrbit_succ` | propext, Quot.sound |
| 247 | `CollatzFrontierCountermodels.acceleratedStep_one` | propext |
| 248 | `CollatzFrontierCountermodels.acceleratedStep_two` | propext |
| 249 | `CollatzFrontierCountermodels.acceleratedOrbit_one` | propext, Quot.sound |
| 250 | `CollatzFrontierCountermodels.accelerated_one_orbitOddReal` | propext, Classical.choice, Quot.sound |
| 251 | `CollatzFrontierCountermodels.accelerated_one_parity_tendsto` | propext, Classical.choice, Quot.sound |
| 252 | `CollatzFrontierCountermodels.binaryReal` | propext, Classical.choice, Quot.sound |
| 253 | `CollatzFrontierCountermodels.binaryReal_one` | propext, Classical.choice, Quot.sound |
| 254 | `CollatzFrontierCountermodels.sum_binaryReal_one` | propext, Classical.choice, Quot.sound |
| 255 | `CollatzFrontierCountermodels.binary_one_tendsto_prefixAverage` | propext, Classical.choice, Quot.sound |
| 256 | `CollatzFrontierCountermodels.accelerated_parity_frequency_ne_binary_frequency` | propext, Classical.choice, Quot.sound |
| 257 | `CollatzFrontierAudit.acceleratedStep` | Nessuno |
| 258 | `CollatzFrontierAudit.acceleratedOrbit` | Nessuno |
| 259 | `CollatzFrontierAudit.size_step_zero` | propext, Quot.sound |
| 260 | `CollatzFrontierAudit.size_step_one_boundary` | propext, Quot.sound |
| 261 | `CollatzFrontierAudit.overflow_threshold_must_be_nonstrict` | propext, Quot.sound |
| 262 | `CollatzFrontierAudit.requested_size_tests` | propext, Quot.sound |
| 263 | `CollatzFrontierAudit.size_power_two_not_le_exponent` | propext, Quot.sound |
| 264 | `CollatzFrontierAudit.power_two_has_bit_at_exponent` | propext, Quot.sound |
| 265 | `CollatzFrontierAudit.one_shows_L_sub_one_window_is_too_short` | propext, Quot.sound |
| 266 | `CollatzFrontierAudit.odd_size_ne_zero` | propext, Classical.choice, Quot.sound |
| 267 | `CollatzFrontierAudit.zero_testBit_window` | propext, Quot.sound |
| 268 | `CollatzFrontierAudit.cappedSucc` | Nessuno |
| 269 | `CollatzFrontierAudit.cappedSucc_le` | propext, Quot.sound |
| 270 | `CollatzFrontierAudit.cappedSucc_iterate_le` | propext, Quot.sound |
| 271 | `CollatzFrontierAudit.cappedSucc_iterate_of_le` | propext, Quot.sound |
| 272 | `CollatzFrontierAudit.weak_power_bound_has_no_forced_prefix_repeat` | propext, Quot.sound |
| 273 | `CollatzFrontierAudit.accelerated_zero_has_positive_period` | propext, Classical.choice, Quot.sound |
| 274 | `CollatzFrontierAudit.AllPeriodicPointsTrivial` | Nessuno |
| 275 | `CollatzFrontierAudit.all_natural_cycle_exclusion_is_false` | propext, Classical.choice, Quot.sound |
| 276 | `CollatzFrontierAudit.AffineMembership` | propext |
| 277 | `CollatzFrontierAudit.PositiveAffineMembership` | propext |
| 278 | `CollatzFrontierAudit.affine_membership_has_arbitrary_height` | propext, Classical.choice, Quot.sound |
| 279 | `CollatzFrontierAudit.no_uniform_rank_from_affine_membership` | propext, Classical.choice, Quot.sound |
| 280 | `CollatzFrontierAudit.OnlyTrivialPositiveCycles` | Nessuno |
| 281 | `CollatzFrontierAudit.LegacyCarryShape` | Nessuno |
| 282 | `CollatzFrontierAudit.oddCount` | propext, Classical.choice, Quot.sound |
| 283 | `CollatzFrontierAudit.cesaroMean` | propext, Classical.choice, Quot.sound |
| 284 | `CollatzFrontierAudit.thetaCrit` | propext, Classical.choice, Quot.sound |
| 285 | `CollatzFrontierAudit.thetaCrit_pos` | propext, Classical.choice, Quot.sound |
| 286 | `CollatzFrontierAudit.BinaryProgram` | Nessuno |
| 287 | `CollatzFrontierAudit.binaryProgram` | propext |
| 288 | `CollatzFrontierAudit.BinaryFinitary` | Nessuno |
| 289 | `CollatzFrontierAudit.binaryTrueCount` | propext, Classical.choice, Quot.sound |
| 290 | `CollatzFrontierAudit.binaryFrequency` | propext, Classical.choice, Quot.sound |
| 291 | `CollatzFrontierAudit.HighBinaryFrequency` | propext, Classical.choice, Quot.sound |
| 292 | `CollatzFrontierAudit.binaryProgram_finitary` | propext, Classical.choice, Quot.sound |
| 293 | `CollatzFrontierAudit.binaryTrueCount_eq_of_tail_false` | propext, Classical.choice, Quot.sound |
| 294 | `CollatzFrontierAudit.binaryTrueCount_eventually_constant` | propext, Classical.choice, Quot.sound |
| 295 | `CollatzFrontierAudit.binaryFrequency_eventually_eq` | propext, Classical.choice, Quot.sound |
| 296 | `CollatzFrontierAudit.tendsto_binaryFrequency_of_finitary` | propext, Classical.choice, Quot.sound |
| 297 | `CollatzFrontierAudit.not_highBinaryFrequency` | propext, Classical.choice, Quot.sound |
| 298 | `CollatzFrontierAudit.LegacyNaturalCarry` | propext, Classical.choice, Quot.sound |
| 299 | `CollatzFrontierAudit.HasOddFrequencyLimSupBelow` | propext, Classical.choice, Quot.sound |
| 300 | `CollatzFrontierAudit.AcceleratedRigidity` | propext, Classical.choice, Quot.sound |
| 301 | `CollatzFrontierAudit.oddStep` | Nessuno |
| 302 | `CollatzFrontierAudit.le_iterate_of_lt_step` | propext, Quot.sound |
| 303 | `CollatzFrontierAudit.no_positive_period_of_lt_step` | propext, Quot.sound |
| 304 | `CollatzFrontierAudit.oddStep_onlyTrivialPositiveCycles` | propext, Quot.sound |
| 305 | `CollatzFrontierAudit.oddStep_legacyNaturalCarry` | propext, Classical.choice, Quot.sound |
| 306 | `CollatzFrontierAudit.oddStep_preserves_odd` | propext, Quot.sound |
| 307 | `CollatzFrontierAudit.oddStep_iterate_odd` | propext, Quot.sound |
| 308 | `CollatzFrontierAudit.oddStep_oddCount` | propext, Classical.choice, Quot.sound |
| 309 | `CollatzFrontierAudit.oddStep_cesaroMean` | propext, Classical.choice, Quot.sound |
| 310 | `CollatzFrontierAudit.oddStep_cesaroMean_tendsto` | propext, Classical.choice, Quot.sound |
| 311 | `CollatzFrontierAudit.oddStep_limsup` | propext, Classical.choice, Quot.sound |
| 312 | `CollatzFrontierAudit.thetaCrit_lt_one` | propext, Classical.choice, Quot.sound |
| 313 | `CollatzFrontierAudit.oddStep_not_acceleratedRigidity` | propext, Classical.choice, Quot.sound |
| 314 | `CollatzFrontierAudit.legacy_natural_carry_does_not_imply_accelerated_rigidity` | propext, Classical.choice, Quot.sound |
| 315 | `CollatzFrontierAudit.RefinedNaturalCarry` | propext, Classical.choice, Quot.sound |
| 316 | `CollatzFrontierAudit.rigidity_of_refinedNaturalCarry` | propext, Classical.choice, Quot.sound |
| 317 | `CollatzFrontierReduction.bitLength` | propext, Quot.sound |
| 318 | `CollatzFrontierReduction.OrbitBounded` | Nessuno |
| 319 | `CollatzFrontierReduction.PowerBounded` | propext |
| 320 | `CollatzFrontierReduction.SizeBounded` | propext, Quot.sound |
| 321 | `CollatzFrontierReduction.FiniteBitSupport` | propext |
| 322 | `CollatzFrontierReduction.acceleratedStep_eq_bitLength_component` | Nessuno |
| 323 | `CollatzFrontierReduction.bitLength_acceleratedStep_of_even` | propext, Classical.choice, Quot.sound |
| 324 | `CollatzFrontierReduction.bitLength_acceleratedStep_eq_or_eq_add_one_of_odd_pos` | propext, Classical.choice, Quot.sound |
| 325 | `CollatzFrontierReduction.bitLength_acceleratedStep_eq_add_one_iff_of_odd_pos` | propext, Classical.choice, Quot.sound |
| 326 | `CollatzFrontierReduction.bitLength_acceleratedStep_eq_iff_of_odd_pos` | propext, Classical.choice, Quot.sound |
| 327 | `CollatzFrontierReduction.orbitBounded_iff_powerBounded` | propext, Quot.sound |
| 328 | `CollatzFrontierReduction.orbitBounded_iff_sizeBounded` | propext, Classical.choice, Quot.sound |
| 329 | `CollatzFrontierReduction.orbitBounded_iff_finiteBitSupport` | propext, Quot.sound |
| 330 | `CollatzFrontierReduction.exists_positive_period_of_powerBounded` | propext, Classical.choice, Quot.sound |
| 331 | `CollatzFrontierReduction.exists_positive_period_of_orbitBounded` | propext, Classical.choice, Quot.sound |
| 332 | `CollatzFrontierReduction.Coherent2AdicInt` | propext, Quot.sound |
| 333 | `CollatzFrontierReduction.natTo2Adic` | propext, Quot.sound |
| 334 | `CollatzFrontierReduction.StabilizesFrom` | propext, Quot.sound |
| 335 | `CollatzFrontierReduction.OrbitHighBitStabilization` | propext, Quot.sound |
| 336 | `CollatzFrontierReduction.stabilizesFrom_natTo2Adic_iff_lt_twoPow` | propext, Classical.choice, Quot.sound |
| 337 | `CollatzFrontierReduction.orbitBounded_iff_orbitHighBitStabilization` | propext, Classical.choice, Quot.sound |
| 338 | `CollatzFrontierReduction.isFinitaryProgram_natTo2Adic` | propext, Classical.choice, Quot.sound |
| 339 | `CollatzFrontierReduction.orbitBounded_iff_boundedOrbit` | Nessuno |
| 340 | `CollatzFrontierReduction.PeriodicFinitaryObstruction` | propext |
| 341 | `CollatzFrontierReduction.periodicFinitaryObstruction_iff_onlyTrivialPositiveCycles` | propext, Classical.choice, Quot.sound |
| 342 | `CollatzFrontierReduction.AperiodicHighTailObstruction` | propext, Classical.choice, Quot.sound |
| 343 | `CollatzFrontierReduction.refinedCarry_iff_periodic_and_aperiodic` | propext, Classical.choice, Quot.sound |
| 344 | `CollatzFrontierReduction.Level6_PenultimateCarryAndBakerBridge` | propext, Classical.choice, Quot.sound |
| 345 | `CollatzFrontierReduction.Level7_CompleteCollatzConjecture` | Nessuno |
