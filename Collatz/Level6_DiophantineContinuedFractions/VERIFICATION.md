# Verifica del Livello 6

## Esito meccanico

**Modulo autonomo compilato, audit assiomatico completo e ricomputazioni finite superate.** Sono verificati risultati
aritmetici, dinamici e architetturali; **non la congettura di Collatz in modo incondizionato**. I sorgenti dei Livelli
1–5 non sono stati modificati.

Toolchain: Lean `4.33.1`, Mathlib del progetto. Il modulo ha il solo `import Mathlib` e `warningAsError` attivo.

SHA-256 del modulo verificato:

```text
e904daa7bbabb2950711d263627e50d0c38a1cf371803fbfe514db02b2fcfcbc  CollatzContinuedFractions.lean
```

Gli hash di sorgenti, script, manifest e documenti sono in `checks/SHA256SUMS`.

## 1. Compilazione e audit del sorgente

| Comando | Esito | Misura | Log |
|---|---:|---:|---|
| `lake env lean Collatz/Level6_DiophantineContinuedFractions/CollatzContinuedFractions.lean` | `0` | log vuoto | `checks/module-direct.log` |
| `lake build Collatz` | `0` | **8.712 job** | `checks/lake-collatz.log` |
| `lake build` | `0` | **8.724 job** | `checks/lake-all.log` |
| `python3 Collatz/Level6_DiophantineContinuedFractions/work/audit_source.py` | `0` | 3 `PASS` | `checks/source-audit.log` |

Nei log di build non compaiono `warning:` o `error:`. L'audit elimina i commenti Lean annidati e conferma zero
`sorry`, `admit`, `native_decide`, `opaque` e dichiarazioni `axiom`; l'unico import è `Mathlib`.

L'integrazione ha corretto due difetti meccanici senza cambiare gli enunciati accettati:

1. `assemble.py` ora conserva tutte le sezioni ripetute dello stesso namespace invece di troncare
   `IndependentAudit.lean` alla prima chiusura;
2. il wrapper power-only ricava `0<C` da `hpos`, `herror` e dalla positività del denominatore, poi solleva il
   parametro `C : ℤ` a `ℕ` per applicare il lemma indipendente senza modificare il tipo pubblico.

## 2. Copertura delle dichiarazioni e assiomi

Generazione e controllo:

```bash
python3 Collatz/Level6_DiophantineContinuedFractions/work/generate_axioms.py
lake env lean Collatz/Level6_DiophantineContinuedFractions/checks/Axioms.lean
python3 Collatz/Level6_DiophantineContinuedFractions/work/check_axioms.py
```

Risultato:

```text
PASS: 334/334 named public declaration reports
PASS: only standard axioms: Classical.choice, Quot.sound, propext
PASS: 1 private declarations also checked by the module build
```

Le 334 voci comprendono 261 `theorem`, 56 `def`, 11 `abbrev`, 4 `structure`, 1 `inductive` e 1 `instance`. Il parser elimina i
commenti annidati, gestisce gli attributi e verifica assenza di duplicati, copertura esatta e assiomi ammessi. Il
singolo lemma privato è coperto dalla build del modulo e dalle dipendenze pubbliche; non compare `sorryAx` o alcun
assioma custom.

L'output grezzo è `checks/axioms.log`, il manifest è `checks/declarations.json`, il riepilogo è
`checks/axioms-summary.json`. La tabella completa è nella sezione 8.

## 3. Test indipendenti

Comando:

```bash
python3 Collatz/Level6_DiophantineContinuedFractions/work/independent_checks.py
```

Esito `0`; log `checks/independent-checks.log`. Il programma project-owned reimplementa le definizioni e non importa
né analizza il codice Lean.

| Copertura | Controlli |
|---|---:|
| Piccoli periodi non banali `3≤n≤150`, `1≤k≤12` | 1.776 |
| Casi positivi totali `1≤n≤150`, `1≤k≤12` | 1.800 |
| Prefissi bit-balance `1≤n≤128`, `0≤k≤16` | 2.176 |
| Singoli passi pari/overflow/nonoverflow | 17.408 |
| Parole di parità di lunghezza `0,…,12` | 8.191 |
| Identità `suffixFrom_eval`, `0≤d,r≤12` | 169 |
| Totale assertion, inclusi anchor e confronti CF | **59.879** |

I 12 ritorni nella scansione positiva sono soltanto a `n=1,2` e tempi pari. Il massimo rapporto sharp è `1944/13` a
`(k,S)=(8,5)`. Sono verificate le ricorrenze delle ridotte, il prefisso CF indipendente, i due bracket interi e i tre
contromodelli. Le condizioni power-only danno tre successi e tre insuccessi, stabili fra precisioni decimali di 90 e
160 cifre. Le ricomputazioni restano finite e non vengono promosse a prova globale.

## 4. Revisione Ultramath e fonti

Lo swarm iniziale `smxxhkmxc`, otto membri `moonshotai/kimi-k3.1-pro`, è terminato **solved**. Tutti gli otto report
sono stati letti, ricompilati con `-DwarningAsError=true` e accettati prima dell'integrazione. Le direzioni coprono:
bound/Legendre, API e letteratura, CF, piccoli periodi, bit balance, correzione sharp, architettura L7/L8 e audit
indipendente.

La verifica finale indipendente e la copia dei suoi esiti sono documentate in `checks/11-model.md`.

Le fonti primarie e i loro limiti sono discussi in `work/LiteratureApiAudit.md`:

- installazione effettiva di `Real.exists_convs_eq_rat` e `Real.convs_eq_convergent` nella Mathlib locale;
- Simons–de Weger, Lemma 4 e Corollario 5: `0<Λ<∑1/x_i`, quindi `0<Λ<m/x_min` con `m` minimi locali;
- versione autore 1.44 (2010), versione pubblicata Acta Arithmetica (2005), DOI `10.4064/aa117-1-3`;
- Hercher v3 (2023), `arXiv:2201.00406`, per la distinzione fra minimi locali e periodo.

La letteratura non sostituisce i certificati Lean. Le conclusioni classiche su `m`-cicli non sono rivendicate come
nuove dimostrazioni nel modulo e non chiudono i campi Level 7.

## 5. Controlli Siege

Il gate restituisce:

```text
PROVED #11. The argument was checked by: lean, model.
  self: PASS: lettura della copia pulita, quantificatori, tutti i casi, soglie e confini condizionati; nessun gap trovato
  compute: PASS: 59879 assertion indipendenti su piccoli periodi, 2176 bilanci, 8191 parole, CF, potenze e contromodelli
  lean: PASS: build diretta senza warning, Collatz 8712 job, completa 8724 job, 334/334 report standard piu' un privato e tipi confrontati
  model: PASS: quattro direzioni finali Ultramath accettate dopo riesecuzione; gap inductive dell'audit corretto e verificato 334/334
```

Sono registrati:

- `checks/11-proof.md`: copia pulita dell'enunciato e dell'argomento;
- `checks/11-read.md`: lettura `self`, non indipendente;
- `checks/11-compute.md`: ricomputazione finita;
- `checks/11-lean.md`: build, assiomi e confronto dei tipi;
- `checks/11-model.md`: quattro revisioni finali da altri modelli, rieseguite dal coordinatore.

Nessun controllo richiesto dal profilo adottato è stato saltato. L'output è salvato in `checks/siege-gate.log`; gli
inserimenti append-only sono in `checks/ledger-commands.log`.

Comando del gate:

```bash
python3 .skill/siege-workflow/scripts/ledger.py gate Collatz/Level6_DiophantineContinuedFractions
```

## 6. Limiti e controlli non rivendicati

- `DiophantineFinitePrefixRigidity`, le tre esclusioni di cicli e i due rami Lyapunov restano **[H]**; nessun abitante
  viene costruito.
- `level6_and_level7_implies_level8` è **[C]**, non una prova incondizionata di Collatz.
- Il bound con numeratore uno richiede un dato come `C≤3^S`; minimalità, grande altezza o il bound sharp del Livello 3
  non bastano. Il contromodello astratto non è spacciato per un'orbita reale.
- Il test power-only è sufficiente, non necessario. `0/1`, `1/2` e `41/65` sono certificate dalla valutazione CF,
  non escluse dal fallimento del test.
- L'esclusione dei piccoli periodi vale soltanto per `1≤k≤12` e non richiede minimalità del periodo. Non viene detto
  nulla per `k≥13`.
- Small-height e small-period sono distinti; il residuo non-convergente di grande altezza resta esplicito.
- La positività è essenziale per il bit balance. Non si assume che ogni orbita sia non-overflow: `n=3` è un
  controesempio.
- La stabilizzazione o un caso convergente non danno un rango effettivo uniforme, né chiudono automaticamente i campi
  aperti.
- I test Python sono controlli indipendenti finiti; la validità generale degli enunciati deriva dal kernel Lean.
- La fedeltà degli enunciati è rispetto a `problem.md` e al brief matematico; il lavoro non è una riproduzione
  formale completa degli articoli citati.

## 7. Riproducibilità e idempotenza

Il controllo `checks/idempotence.log` ha exit status `0` e confronta i file byte per byte prima e dopo una seconda
esecuzione:

```text
PASS: assembler is byte-idempotent
PASS: axiom generator and manifest are byte-idempotent
PASS: complete axiom-table updater is byte-idempotent
```

Anche m3 aveva riprodotto il modulo due volte in una directory scratch, con lo stesso SHA-256 del file consegnato.

Per rigenerare la tabella assiomatica dal log reale:

```bash
python3 Collatz/Level6_DiophantineContinuedFractions/work/update_axiom_table.py
```

Per controllare gli hash, dalla directory di questo livello:

```bash
sha256sum -c checks/SHA256SUMS
```

## 8. Tabella completa `#print axioms`

Ogni riga riporta una delle 334 dichiarazioni pubbliche del modulo e gli assiomi mostrati dal comando reale
`#print axioms`. “Nessuno” significa `does not depend on any axioms`. La colonna “Riga” indica la posizione nel
modulo integrato usato per il controllo.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Tipo | Riga | Assiomi |
|---:|---|---|---:|---|
| 1 | `CollatzDiophantineRigidity.acceleratedStep` | def | 15 | Nessuno |
| 2 | `CollatzDiophantineRigidity.acceleratedOrbit` | def | 19 | Nessuno |
| 3 | `CollatzDiophantineRigidity.acceleratedOrbit_zero` | theorem | 21 | Nessuno |
| 4 | `CollatzDiophantineRigidity.acceleratedOrbit_succ` | theorem | 23 | propext, Quot.sound |
| 5 | `CollatzDiophantineRigidity.cycleOdds` | def | 28 | Nessuno |
| 6 | `CollatzDiophantineRigidity.cycleCorrectionZ` | def | 34 | propext |
| 7 | `CollatzDiophantineRigidity.cycleCorrectionZ_zero` | theorem | 40 | propext |
| 8 | `CollatzDiophantineRigidity.cycleCorrectionZ_succ_of_even` | theorem | 42 | propext |
| 9 | `CollatzDiophantineRigidity.cycleCorrectionZ_succ_of_odd` | theorem | 47 | propext |
| 10 | `CollatzDiophantineRigidity.cycleOdds_zero` | theorem | 52 | Nessuno |
| 11 | `CollatzDiophantineRigidity.cycleOdds_succ_of_even` | theorem | 54 | propext |
| 12 | `CollatzDiophantineRigidity.cycleOdds_succ_of_odd` | theorem | 59 | propext |
| 13 | `CollatzDiophantineRigidity.two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ` | theorem | 65 | propext, Quot.sound |
| 14 | `CollatzDiophantineRigidity.cycleCorrection` | def | 113 | propext |
| 15 | `CollatzDiophantineRigidity.cycleCorrection_zero` | theorem | 119 | propext |
| 16 | `CollatzDiophantineRigidity.cycleCorrection_succ_of_even` | theorem | 121 | propext |
| 17 | `CollatzDiophantineRigidity.cycleCorrection_succ_of_odd` | theorem | 126 | propext |
| 18 | `CollatzDiophantineRigidity.natCast_cycleCorrection` | theorem | 131 | propext |
| 19 | `CollatzDiophantineRigidity.cycleCorrectionZ_nonneg` | theorem | 141 | propext |
| 20 | `CollatzDiophantineRigidity.cycleOdds_le` | theorem | 146 | propext |
| 21 | `CollatzDiophantineRigidity.acceleratedStep_pos` | theorem | 157 | propext, Quot.sound |
| 22 | `CollatzDiophantineRigidity.acceleratedOrbit_pos` | theorem | 162 | propext, Quot.sound |
| 23 | `CollatzDiophantineRigidity.cycleCorrectionZ_eq_zero_of_cycleOdds_eq_zero` | theorem | 171 | propext, Quot.sound |
| 24 | `CollatzDiophantineRigidity.cycleCorrection_eq_zero_of_cycleOdds_eq_zero` | theorem | 184 | propext, Quot.sound |
| 25 | `CollatzDiophantineRigidity.cycle_eq_addZ` | theorem | 191 | propext, Quot.sound |
| 26 | `CollatzDiophantineRigidity.cycle_eq_subZ` | theorem | 197 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzDiophantineRigidity.cycle_eq_add` | theorem | 203 | propext, Quot.sound |
| 28 | `CollatzDiophantineRigidity.cycle_eq_sub` | theorem | 212 | propext, Quot.sound |
| 29 | `CollatzDiophantineRigidity.cycle_eq_add_real` | theorem | 219 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzDiophantineRigidity.cycle_eq_sub_real` | theorem | 225 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzDiophantineRigidity.three_pow_le_two_pow_of_cycle` | theorem | 232 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzDiophantineRigidity.cycleCorrection_pos_iff_gap_pos` | theorem | 245 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzDiophantineRigidity.cycle_exp_ratio` | theorem | 270 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzDiophantineRigidity.cycle_log_gap` | theorem | 282 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzDiophantineRigidity.cycleOdds_pos_of_cycle` | theorem | 299 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzDiophantineRigidity.zero_time_closed_and_cycleOdds_zero` | theorem | 314 | Nessuno |
| 37 | `CollatzDiophantineRigidity.zero_orbit_closed_and_cycleOdds_zero` | theorem | 318 | propext, Quot.sound |
| 38 | `CollatzDiophantineRigidity.acceleratedStep_castZ_of_even` | theorem | 330 | propext |
| 39 | `CollatzDiophantineRigidity.acceleratedStep_castZ_of_odd` | theorem | 336 | propext |
| 40 | `CollatzDiophantineRigidity.two_mul_acceleratedStep_castZ_of_even` | theorem | 343 | propext |
| 41 | `CollatzDiophantineRigidity.two_mul_acceleratedStep_castZ_of_odd` | theorem | 351 | propext, Quot.sound |
| 42 | `CollatzDiophantineRigidity.trivial_cycle_one_odd_step_at_zero` | theorem | 359 | propext |
| 43 | `CollatzDiophantineRigidity.trivial_cycle_two_odd_step_at_one` | theorem | 365 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzDiophantineRigidity.trivial_cycle_from_one` | theorem | 371 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzDiophantineRigidity.trivial_cycle_from_two` | theorem | 376 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzDiophantineRigidity.oddCount` | def | 380 | Nessuno |
| 47 | `CollatzDiophantineRigidity.cycleCorrection_pos_of_cycleOdds_pos` | theorem | 384 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzDiophantineRigidity.cycleCorrection_le` | theorem | 397 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzDiophantineRigidity.exists_correction_eq_two_pow_of_cycleOdds_eq_one` | theorem | 426 | propext, Quot.sound |
| 50 | `CollatzDiophantineRigidity.single_odd_cycle_classify` | theorem | 445 | propext, Quot.sound |
| 51 | `CollatzDiophantineRigidity.single_odd_cycle_values` | theorem | 455 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzDiophantineRigidity.single_odd_cycle_eq_one_of_odd` | theorem | 503 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzDiophantineRigidity.diophantineLambda` | def | 512 | propext |
| 54 | `CollatzDiophantineRigidity.diophantineLambda_pos` | theorem | 515 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzDiophantineRigidity.cycle_le_correction_ratio` | theorem | 527 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzDiophantineRigidity.cycleCorrection_scaled_bound` | theorem | 549 | propext, Classical.choice, Quot.sound |
| 57 | `CollatzDiophantineRigidity.cycleCorrection_bound` | theorem | 579 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzDiophantineRigidity.cycle_le_sharp_correction_ratio` | theorem | 597 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzLevel6Integration.logTwoOverLogThree` | def | 635 | propext, Classical.choice, Quot.sound |
| 60 | `CollatzLevel6Integration.cycleLogGap` | def | 638 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzLevel6Integration.rationalSlope` | def | 642 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzLevel6Integration.ratCast_rationalSlope` | theorem | 644 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzLevel6Integration.rationalSlope_den_dvd` | theorem | 649 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzLevel6Integration.rationalSlope_den_le` | theorem | 655 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzLevel6Integration.rationalSlope_den_eq_of_coprime` | theorem | 660 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzLevel6Integration.logThree_pos` | theorem | 668 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzLevel6Integration.logThree_ne_zero` | theorem | 670 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzLevel6Integration.cycleLogGap_eq_log_div` | theorem | 673 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzLevel6Integration.logRatio_sub_slope` | theorem | 679 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzLevel6Integration.cycleLogGap_pos_of_power_lt` | theorem | 689 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzLevel6Integration.slope_lt_logRatio_of_power_lt` | theorem | 697 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzLevel6Integration.cycleLogGap_bounds_int` | theorem | 708 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzLevel6Integration.cycle_slope_lt_logRatio_int` | theorem | 750 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzLevel6Integration.cycle_abs_logRatio_sub_slope_int` | theorem | 762 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzLevel6Integration.cycle_logRatio_error_int` | theorem | 773 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzLevel6Integration.logRatio_error_lt_legendre_of_threshold` | theorem | 792 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzLevel6Integration.cycle_legendre_error_int` | theorem | 811 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzLevel6Integration.cycle_logRatio_error_lt_one_of_correction_le` | theorem | 823 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzLevel6Integration.cycle_legendre_error_of_correction_le` | theorem | 841 | propext, Classical.choice, Quot.sound |
| 80 | `CollatzLevel6Integration.logRatio_legendre_error_reduced_denominator` | theorem | 858 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzLevel6Integration.cycle_exists_convs_int` | theorem | 878 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzLevel6Integration.cycle_exists_convs_of_correction_le` | theorem | 890 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzLevel6.logRatio` | def | 915 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzLevel6.CFPrefix` | inductive | 920 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzLevel6.cfValue` | def | 926 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzLevel6.CFPrefix.head_floor` | theorem | 932 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzLevel6.CFPrefix.tail` | theorem | 937 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzLevel6.CFPrefix.take` | theorem | 942 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzLevel6.convergent_eq_cfValue` | theorem | 954 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzLevel6.PositiveTail` | def | 970 | Nessuno |
| 91 | `CollatzLevel6.cfPrefix_of_between` | theorem | 976 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzLevel6.logPrefix` | def | 1025 | Nessuno |
| 93 | `CollatzLevel6.cfPrefix_lower` | theorem | 1028 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzLevel6.cfPrefix_upper` | theorem | 1044 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzLevel6.logRatio_gt_of_threePow_lt_twoPow` | theorem | 1060 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzLevel6.logRatio_lt_of_twoPow_lt_threePow` | theorem | 1072 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzLevel6.logRatio_lower_bracket` | theorem | 1083 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzLevel6.logRatio_upper_bracket` | theorem | 1087 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzLevel6.cfPrefix_logRatio` | theorem | 1092 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzLevel6.convs_eq_cfValue` | theorem | 1099 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzLevel6.convs_logRatio_0` | theorem | 1105 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzLevel6.convs_logRatio_1` | theorem | 1110 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzLevel6.convs_logRatio_2` | theorem | 1115 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzLevel6.convs_logRatio_3` | theorem | 1120 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzLevel6.convs_logRatio_4` | theorem | 1125 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzLevel6.convs_logRatio_5` | theorem | 1130 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzLevel6.convs_logRatio_6` | theorem | 1135 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzLevel6.convs_logRatio_7` | theorem | 1140 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzLevel6.convs_logRatio_8` | theorem | 1145 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzLevel6.convs_logRatio_9` | theorem | 1150 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzLevel6.convs_logRatio_10` | theorem | 1155 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzLevel6.den_natCast_div_dvd` | theorem | 1162 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzLevel6.exists_convs_eq_natCast_div` | theorem | 1169 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzLevel6.logRatio_sub_natCast_div` | theorem | 1191 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzLevel6.exists_convs_of_log_gap_of_scale` | theorem | 1203 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzLevel6.exists_convs_of_log_gap_of_correction_le` | theorem | 1235 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzLevel6LiteratureAudit.legendre_of_exact_hypothesis` | theorem | 1264 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzLevel6LiteratureAudit.auditStep` | def | 1270 | Nessuno |
| 119 | `CollatzLevel6LiteratureAudit.auditOrbit` | def | 1274 | Nessuno |
| 120 | `CollatzLevel6LiteratureAudit.auditOdds` | def | 1277 | Nessuno |
| 121 | `CollatzLevel6LiteratureAudit.auditCorrection` | def | 1282 | propext |
| 122 | `CollatzLevel6LiteratureAudit.auditOrbit_succ` | theorem | 1288 | propext, Quot.sound |
| 123 | `CollatzLevel6LiteratureAudit.fourfold_trivial_cycle_data` | theorem | 1293 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzLevel6LiteratureAudit.one_le_fourfold_trivial_prefix` | theorem | 1298 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzLevel6LiteratureAudit.fourfold_trivial_gap_gt_one` | theorem | 1304 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzLevel6LiteratureAudit.fourfold_trivial_scaled_error_gt_unit` | theorem | 1310 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzLevel6LiteratureAudit.fourfold_trivial_integer_equation` | theorem | 1324 | propext |
| 128 | `CollatzLevel6LiteratureAudit.fourfold_trivial_correction_bound` | theorem | 1329 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzLevel6Correction.oddCount` | def | 1350 | Nessuno |
| 130 | `CollatzLevel6Correction.correction` | def | 1355 | propext |
| 131 | `CollatzLevel6Correction.oddCount_zero` | theorem | 1359 | Nessuno |
| 132 | `CollatzLevel6Correction.correction_zero` | theorem | 1361 | propext |
| 133 | `CollatzLevel6Correction.oddCount_succ` | theorem | 1363 | Nessuno |
| 134 | `CollatzLevel6Correction.correction_succ` | theorem | 1366 | propext |
| 135 | `CollatzLevel6Correction.oddCount_succ_of_odd` | theorem | 1370 | propext |
| 136 | `CollatzLevel6Correction.oddCount_succ_of_even` | theorem | 1374 | propext |
| 137 | `CollatzLevel6Correction.correction_succ_of_odd` | theorem | 1378 | propext |
| 138 | `CollatzLevel6Correction.correction_succ_of_even` | theorem | 1382 | propext |
| 139 | `CollatzLevel6Correction.oddCount_le_length` | theorem | 1386 | propext, Quot.sound |
| 140 | `CollatzLevel6Correction.oddCount_eq_zero_of_all_even` | theorem | 1393 | propext |
| 141 | `CollatzLevel6Correction.correction_eq_zero_of_all_even` | theorem | 1403 | propext |
| 142 | `CollatzLevel6Correction.OddSuffix` | def | 1414 | Nessuno |
| 143 | `CollatzLevel6Correction.all_even_of_oddCount_eq_zero` | theorem | 1417 | propext, Quot.sound |
| 144 | `CollatzLevel6Correction.correction_pos_of_oddCount_pos` | theorem | 1433 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzLevel6Correction.oddSuffix_succ_of_odd` | theorem | 1446 | Nessuno |
| 146 | `CollatzLevel6Correction.oddSuffix_succ_of_even` | theorem | 1456 | propext, Quot.sound |
| 147 | `CollatzLevel6Correction.suffixFrom` | def | 1472 | Nessuno |
| 148 | `CollatzLevel6Correction.suffixFrom_apply` | theorem | 1474 | Nessuno |
| 149 | `CollatzLevel6Correction.oddCount_suffixFrom_self` | theorem | 1476 | propext |
| 150 | `CollatzLevel6Correction.correction_suffixFrom_self` | theorem | 1481 | propext |
| 151 | `CollatzLevel6Correction.suffixFrom_eval` | theorem | 1487 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzLevel6Correction.correction_scaled_bound` | theorem | 1512 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzLevel6Correction.correction_bound` | theorem | 1542 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzLevel6Correction.correction_scaled_bound_eq_iff_oddSuffix` | theorem | 1560 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzLevel6Correction.correction_bound_eq_iff_oddSuffix` | theorem | 1625 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzLevel6Correction.correction_bound_attained` | theorem | 1650 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzLevel6Correction.correction_scaled_bound_attained` | theorem | 1659 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzLevel6Correction.correction_20_gt_three_pow_oddCount` | theorem | 1668 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzLevel6Correction.closed_eq_sharp_ratio_of_bound` | theorem | 1677 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzLevel6Correction.closed_eq_sharp_mul_of_bound` | theorem | 1700 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzDiophantineRigidity.cycle_le_sharp_correction_ratio_sub_two_pow` | theorem | 1721 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzDiophantineRigidity.cycle_add_two_pow_div_gap_le_original_ratio` | theorem | 1743 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzDiophantineRigidity.cycle_mul_gap_add_two_pow_le_sharp` | theorem | 1758 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzDiophantineRigidity.actual_prefix_correction_bound_attained` | theorem | 1770 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzLevel6BitBalance.acceleratedStep` | def | 1794 | Nessuno |
| 166 | `CollatzLevel6BitBalance.acceleratedOrbit` | def | 1798 | Nessuno |
| 167 | `CollatzLevel6BitBalance.acceleratedOrbit_zero` | theorem | 1800 | Nessuno |
| 168 | `CollatzLevel6BitBalance.acceleratedOrbit_succ` | theorem | 1802 | propext, Quot.sound |
| 169 | `CollatzLevel6BitBalance.cycleOdds` | def | 1807 | Nessuno |
| 170 | `CollatzLevel6BitBalance.cycleOdds_zero` | theorem | 1811 | Nessuno |
| 171 | `CollatzLevel6BitBalance.IsOddNonoverflow` | def | 1814 | propext, Quot.sound |
| 172 | `CollatzLevel6BitBalance.isOddNonoverflowDecidable` | instance | 1817 | propext, Quot.sound |
| 173 | `CollatzLevel6BitBalance.oddNonoverflows` | def | 1822 | propext, Quot.sound |
| 174 | `CollatzLevel6BitBalance.oddNonoverflows_zero` | theorem | 1826 | propext, Quot.sound |
| 175 | `CollatzLevel6BitBalance.AllOddOverflow` | def | 1829 | propext, Quot.sound |
| 176 | `CollatzLevel6BitBalance.NoOddOverflow` | def | 1834 | propext, Quot.sound |
| 177 | `CollatzLevel6BitBalance.acceleratedStep_pos` | theorem | 1840 | propext, Quot.sound |
| 178 | `CollatzLevel6BitBalance.acceleratedOrbit_pos` | theorem | 1844 | propext, Quot.sound |
| 179 | `CollatzLevel6BitBalance.two_mul_acceleratedStep_of_even` | theorem | 1852 | propext, Quot.sound |
| 180 | `CollatzLevel6BitBalance.two_mul_acceleratedStep_of_odd` | theorem | 1860 | propext, Quot.sound |
| 181 | `CollatzLevel6BitBalance.size_acceleratedStep_add_one_of_even_pos` | theorem | 1869 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzLevel6BitBalance.lt_acceleratedStep_of_odd` | theorem | 1886 | propext, Quot.sound |
| 183 | `CollatzLevel6BitBalance.size_acceleratedStep_bounds_of_odd_pos` | theorem | 1892 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzLevel6BitBalance.size_acceleratedStep_of_odd_overflow` | theorem | 1909 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzLevel6BitBalance.size_acceleratedStep_of_odd_nonoverflow` | theorem | 1922 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzLevel6BitBalance.cycleOdds_succ_of_even` | theorem | 1936 | propext |
| 187 | `CollatzLevel6BitBalance.cycleOdds_succ_of_odd` | theorem | 1941 | propext |
| 188 | `CollatzLevel6BitBalance.oddNonoverflows_succ_of_even` | theorem | 1946 | propext, Quot.sound |
| 189 | `CollatzLevel6BitBalance.oddNonoverflows_succ_of_overflow` | theorem | 1954 | propext, Quot.sound |
| 190 | `CollatzLevel6BitBalance.oddNonoverflows_succ_of_nonoverflow` | theorem | 1964 | propext, Quot.sound |
| 191 | `CollatzLevel6BitBalance.size_orbit_balance` | theorem | 1977 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzLevel6BitBalance.size_orbit_add_k_le` | theorem | 2004 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzLevel6BitBalance.oddNonoverflows_eq_zero_iff_allOddOverflow` | theorem | 2010 | propext, Quot.sound |
| 194 | `CollatzLevel6BitBalance.size_orbit_add_k_eq_iff_allOddOverflow` | theorem | 2047 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzLevel6BitBalance.size_orbit_add_k_eq_of_allOddOverflow` | theorem | 2055 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzLevel6BitBalance.oddNonoverflows_eq_cycleOdds_of_noOddOverflow` | theorem | 2062 | propext, Quot.sound |
| 197 | `CollatzLevel6BitBalance.size_orbit_add_k_eq_of_noOddOverflow` | theorem | 2081 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzLevel6BitBalance.test_zero_time` | theorem | 2090 | propext, Quot.sound |
| 199 | `CollatzLevel6BitBalance.test_zero_counterexample` | theorem | 2100 | propext, Quot.sound |
| 200 | `CollatzLevel6BitBalance.test_one_allOddOverflow` | theorem | 2106 | propext, Quot.sound |
| 201 | `CollatzLevel6BitBalance.test_nine_noOddOverflow` | theorem | 2117 | propext, Quot.sound |
| 202 | `CollatzLevel6BitBalance.test_nine_two_steps` | theorem | 2128 | propext, Quot.sound |
| 203 | `CollatzLevel78Architecture.acceleratedStep` | def | 2166 | Nessuno |
| 204 | `CollatzLevel78Architecture.acceleratedOrbit` | def | 2170 | Nessuno |
| 205 | `CollatzLevel78Architecture.acceleratedOrbit_zero` | theorem | 2172 | Nessuno |
| 206 | `CollatzLevel78Architecture.acceleratedOrbit_succ` | theorem | 2174 | propext, Quot.sound |
| 207 | `CollatzLevel78Architecture.oddBit` | def | 2179 | Nessuno |
| 208 | `CollatzLevel78Architecture.oddCount` | def | 2182 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzLevel78Architecture.cesaroMean` | def | 2186 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzLevel78Architecture.thetaCrit` | def | 2190 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzLevel78Architecture.HasOddFrequencyLimSupBelow` | def | 2193 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzLevel78Architecture.DiophantineFinitePrefixRigidity` | structure | 2197 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzLevel78Architecture.BoundedOrbit` | def | 2201 | Nessuno |
| 214 | `CollatzLevel78Architecture.EveryPositiveOrbitBounded` | def | 2205 | Nessuno |
| 215 | `CollatzLevel78Architecture.ReachesOne` | def | 2209 | Nessuno |
| 216 | `CollatzLevel78Architecture.PositivePeriodicPoint` | def | 2213 | Nessuno |
| 217 | `CollatzLevel78Architecture.OnlyTrivialPositiveCycles` | def | 2217 | Nessuno |
| 218 | `CollatzLevel78Architecture.StrictDescent` | def | 2221 | Nessuno |
| 219 | `CollatzLevel78Architecture.NoOddOverflowOrbit` | def | 2225 | propext, Quot.sound |
| 220 | `CollatzLevel78Architecture.NonoverflowLyapunovInput` | structure | 2231 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzLevel78Architecture.ClosedPeriodRatio` | def | 2240 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzLevel78Architecture.IsLogTwoDivLogThreeConvergent` | def | 2244 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzLevel78Architecture.ConvergentPeriodicPoint` | def | 2250 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzLevel78Architecture.SmallHeightPeriodicPoint` | def | 2255 | Nessuno |
| 225 | `CollatzLevel78Architecture.SmallHeightResidualCycleExclusion` | def | 2260 | Nessuno |
| 226 | `CollatzLevel78Architecture.ConvergentCycleExclusion` | def | 2266 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzLevel78Architecture.NonconvergentResidualCycleExclusion` | def | 2272 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzLevel78Architecture.Level6_DiophantineContinuedFractionInput` | structure | 2278 | Nessuno |
| 229 | `CollatzLevel78Architecture.Level7_PenultimateBakerConvergentBridge` | structure | 2287 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzLevel78Architecture.Level8_CompleteCollatzConjecture` | def | 2294 | Nessuno |
| 231 | `CollatzLevel78Architecture.iterate_pos` | theorem | 2298 | propext, Quot.sound |
| 232 | `CollatzLevel78Architecture.exists_lt_iterate_eq_of_boundedOrbit` | theorem | 2307 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzLevel78Architecture.boundedOrbit_meets_positive_period` | theorem | 2316 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzLevel78Architecture.reachesOne_of_boundedOrbit` | theorem | 2326 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzLevel78Architecture.boundedOrbit_of_period` | theorem | 2340 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzLevel78Architecture.boundedOrbit_of_reaches_bounded` | theorem | 2351 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzLevel78Architecture.acceleratedStep_pos` | theorem | 2367 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzLevel78Architecture.acceleratedStep_zero` | theorem | 2373 | propext |
| 239 | `CollatzLevel78Architecture.acceleratedStep_one` | theorem | 2376 | propext |
| 240 | `CollatzLevel78Architecture.acceleratedStep_two` | theorem | 2379 | propext |
| 241 | `CollatzLevel78Architecture.acceleratedOrbit_pos` | theorem | 2383 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzLevel78Architecture.accelerated_one_bounded` | theorem | 2388 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzLevel78Architecture.boundedOrbit_of_reachesOne` | theorem | 2393 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzLevel78Architecture.boundedOrbit_of_strictDescent` | theorem | 2398 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzLevel78Architecture.collatz_bounded_of_strictDescent` | theorem | 2422 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzLevel78Architecture.strictDescent_of_level6_and_level7` | theorem | 2429 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzLevel78Architecture.onlyTrivialPositiveCycles_of_level7` | theorem | 2444 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzLevel78Architecture.level6_and_level7_bounded` | theorem | 2455 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzLevel78Architecture.level6_and_level7_implies_level8` | theorem | 2464 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzLevel78Architecture.nonoverflowLyapunovInput_of_full` | theorem | 2476 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzLevel78Architecture.reachesOne_one` | theorem | 2483 | Nessuno |
| 252 | `CollatzLevel78Architecture.reachesOne_two` | theorem | 2486 | propext |
| 253 | `CollatzLevel78Architecture.acceleratedOrbit_zero_start` | theorem | 2490 | propext |
| 254 | `CollatzLevel78Architecture.zero_never_reachesOne` | theorem | 2494 | propext |
| 255 | `CollatzLevel78Architecture.three_not_noOddOverflowOrbit` | theorem | 2502 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzLevel6SmallPeriod.cycle_le_150_of_period_le_12` | theorem | 2525 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzLevel6SmallPeriod.smallPeriod_fin_certificate` | theorem | 2539 | Nessuno |
| 258 | `CollatzLevel6SmallPeriod.no_cycle_of_three_le_of_period_le_12` | theorem | 2548 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzLevel6SmallPeriod.trivial_cycle_witnesses_preserved` | theorem | 2559 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzLevel6SmallPeriod.eq_one_or_two_of_cycle_of_period_le_12` | theorem | 2567 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzL6IndependentAudit.step` | def | 2592 | Nessuno |
| 262 | `CollatzL6IndependentAudit.orbit` | def | 2596 | Nessuno |
| 263 | `CollatzL6IndependentAudit.odds` | def | 2599 | Nessuno |
| 264 | `CollatzL6IndependentAudit.correction` | def | 2604 | propext |
| 265 | `CollatzL6IndependentAudit.step_pos` | theorem | 2611 | propext, Quot.sound |
| 266 | `CollatzL6IndependentAudit.orbit_pos` | theorem | 2616 | propext, Quot.sound |
| 267 | `CollatzL6IndependentAudit.trivial_orbit_length_four` | theorem | 2626 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzL6IndependentAudit.minimal_trivial_orbit_length_eight` | theorem | 2633 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzL6IndependentAudit.trivial_orbit_level3_data` | theorem | 2644 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzL6IndependentAudit.sharp_correction_bound_does_not_bound_numerator_by_one` | theorem | 2650 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzL6IndependentAudit.numerator_one_error_bound_false_on_actual_closed_orbit` | theorem | 2656 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzL6IndependentAudit.corrected_error_bound_on_actual_closed_orbit` | theorem | 2677 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzL6IndependentAudit.numerator_one_error_bound_false_on_minimal_closed_orbit` | theorem | 2698 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzL6IndependentAudit.legendre_of_correction_error_of_exact_threshold` | theorem | 2724 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzL6IndependentAudit.legendre_of_correction_error_of_threshold_le` | theorem | 2749 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzL6IndependentAudit.correction_threshold_le_of_cycle_equation` | theorem | 2773 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzL6IndependentAudit.legendre_of_correction_error_of_cycle_power_threshold` | theorem | 2792 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzL6IndependentAudit.exact_threshold_of_correction_le_three_pow` | theorem | 2806 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzL6IndependentAudit.abstract_threshold_countermodel_data` | theorem | 2820 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzL6IndependentAudit.abstract_threshold_countermodel_correct_error` | theorem | 2829 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzL6IndependentAudit.abstract_threshold_countermodel_legendre_fails` | theorem | 2850 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzL6IndependentAudit.zero_initial_convergent_fails_legendre_test` | theorem | 2889 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzL6IndependentAudit.one_half_convergent_fails_legendre_test` | theorem | 2900 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzL6IndependentAudit.forty_one_over_sixty_five_fails_legendre_test` | theorem | 2918 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzL6IndependentAudit.threePow_le_twoPow_of_cycle_equation` | theorem | 2953 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzL6IndependentAudit.PowerLegendreCondition` | def | 2969 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzL6IndependentAudit.above_candidates_power_opposite` | theorem | 2973 | propext |
| 288 | `CollatzL6IndependentAudit.no_cycle_equation_one_one` | theorem | 2979 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzL6IndependentAudit.no_cycle_equation_665_1054` | theorem | 2986 | propext, Classical.choice, Quot.sound |
| 290 | `CollatzL6IndependentAudit.powerLegendre_5_8` | theorem | 2993 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzL6IndependentAudit.powerLegendre_306_485` | theorem | 2999 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzL6IndependentAudit.powerLegendre_15601_24727` | theorem | 3005 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzL6IndependentAudit.not_powerLegendre_0_1` | theorem | 3011 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzL6IndependentAudit.not_powerLegendre_1_2` | theorem | 3017 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzL6IndependentAudit.not_powerLegendre_41_65` | theorem | 3024 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzContinuedFractions.thetaCrit` | abbrev | 3033 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzContinuedFractions.cycleLogGap` | abbrev | 3036 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzContinuedFractions.rationalSlope` | abbrev | 3039 | propext, Classical.choice, Quot.sound |
| 299 | `CollatzContinuedFractions.acceleratedStep` | abbrev | 3042 | Nessuno |
| 300 | `CollatzContinuedFractions.acceleratedOrbit` | abbrev | 3045 | Nessuno |
| 301 | `CollatzContinuedFractions.cycleOdds` | abbrev | 3049 | Nessuno |
| 302 | `CollatzContinuedFractions.AllOddOverflow` | abbrev | 3052 | propext, Quot.sound |
| 303 | `CollatzContinuedFractions.NoOddOverflow` | abbrev | 3056 | propext, Quot.sound |
| 304 | `CollatzContinuedFractions.size_orbit_balance` | theorem | 3060 | propext, Classical.choice, Quot.sound |
| 305 | `CollatzContinuedFractions.size_orbit_add_k_le` | theorem | 3066 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzContinuedFractions.size_orbit_add_k_eq_iff_allOddOverflow` | theorem | 3071 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzContinuedFractions.size_orbit_add_k_eq_of_noOddOverflow` | theorem | 3077 | propext, Classical.choice, Quot.sound |
| 308 | `CollatzContinuedFractions.legendre_of_exact_hypothesis` | theorem | 3083 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzContinuedFractions.cfPrefix_logRatio` | theorem | 3089 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzContinuedFractions.convs_logRatio_0` | theorem | 3093 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzContinuedFractions.convs_logRatio_1` | theorem | 3097 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzContinuedFractions.convs_logRatio_2` | theorem | 3101 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzContinuedFractions.convs_logRatio_3` | theorem | 3105 | propext, Classical.choice, Quot.sound |
| 314 | `CollatzContinuedFractions.convs_logRatio_4` | theorem | 3109 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzContinuedFractions.convs_logRatio_5` | theorem | 3113 | propext, Classical.choice, Quot.sound |
| 316 | `CollatzContinuedFractions.convs_logRatio_6` | theorem | 3117 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzContinuedFractions.convs_logRatio_7` | theorem | 3121 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzContinuedFractions.convs_logRatio_8` | theorem | 3125 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzContinuedFractions.convs_logRatio_9` | theorem | 3129 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzContinuedFractions.convs_logRatio_10` | theorem | 3133 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzContinuedFractions.slope_lt_logRatio_of_power_lt` | theorem | 3138 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzContinuedFractions.cycle_logRatio_error_int` | theorem | 3144 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzContinuedFractions.cycle_exists_convs_int` | theorem | 3152 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzContinuedFractions.cycle_exists_convs_of_correction_le` | theorem | 3161 | propext, Classical.choice, Quot.sound |
| 325 | `CollatzContinuedFractions.cycle_le_150_of_period_le_12` | theorem | 3172 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzContinuedFractions.no_cycle_of_three_le_of_period_le_12` | theorem | 3177 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzContinuedFractions.eq_one_or_two_of_cycle_of_period_le_12` | theorem | 3182 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzContinuedFractions.cycle_add_two_pow_div_gap_le_original_ratio` | theorem | 3188 | propext, Classical.choice, Quot.sound |
| 329 | `CollatzContinuedFractions.correction_bound_eq_iff_oddSuffix` | theorem | 3197 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzContinuedFractions.cycle_exists_convs_of_power_threshold` | theorem | 3205 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzContinuedFractions.Level6_DiophantineContinuedFractionInput` | abbrev | 3227 | Nessuno |
| 332 | `CollatzContinuedFractions.Level7_PenultimateBakerConvergentBridge` | abbrev | 3231 | propext, Classical.choice, Quot.sound |
| 333 | `CollatzContinuedFractions.Level8_CompleteCollatzConjecture` | abbrev | 3235 | Nessuno |
| 334 | `CollatzContinuedFractions.level6_and_level7_implies_level8` | theorem | 3239 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
