# Verifica del Livello 7

## Esito meccanico e confine matematico

**Modulo autonomo compilato, build complete, audit assiomatico e ricomputazioni superate.** Il teorema centrale a due
campi è dimostrato condizionatamente. **Non è una prova incondizionata di Collatz e non realizza due principi minimali
indipendenti:** Carry è equivalente a Level 8 e Baker è ridondante nella chiusura centrale. La possibile esclusione dei
cicli dal solo lower bound numerico resta aperta nel ledger (#3).

Toolchain: Lean `4.33.1`, Mathlib del progetto. Il modulo ha il solo `import Mathlib` e `warningAsError` attivo.
Livelli 1–6 invariati.

SHA-256 del modulo verificato:

```text
44a05fc7428bc6e2ff872fb103381f2aa40f2c81b03ad86767f76dbaa4757265  CollatzPenultimateBridge.lean
```

Gli hash finali sono in `checks/SHA256SUMS`.

## 1. Compilazione e audit del sorgente

| Comando | Exit | Misura | Log |
|---|---:|---:|---|
| `lake env lean -DwarningAsError=true Collatz/Level7_PenultimateBridge/CollatzPenultimateBridge.lean` | `0` | log vuoto | `checks/module-direct.log` |
| `lake build Collatz` | `0` | **8.713 job** | `checks/lake-collatz.log` |
| `lake build` | `0` | **8.725 job** | `checks/lake-all.log` |
| `python3 Collatz/Level7_PenultimateBridge/work/audit_source.py` | `0` | 3 `PASS` | `checks/source-audit.log` |

Nei log non compaiono `warning:` o `error:`. L'audit elimina i commenti annidati e conferma zero `sorry`, `admit`,
`native_decide`, `opaque` e dichiarazioni `axiom`; l'unico import è `Mathlib`.

Gli adapter tra namespace dimostrano uguaglianza del passo per equazioni, dell'orbita per iterazione e del conteggio
dispari per induzione. Non sono assunzioni di equivalenza gratuite. `legacyObligations_of_penultimate` costruisce tutti
i casi esplicitamente; non converte dati affini in cicli effettivi.

## 2. Copertura delle dichiarazioni e assiomi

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

Le 245 voci comprendono 182 `theorem`, 58 `def`, 3 `structure`, 1 `abbrev` e 1 `instance`. Il parser elimina commenti
annidati, gestisce attributi e `inductive`, verifica duplicati, copertura e assiomi ammessi. Non compare `sorryAx` o
assiomi custom. `smallPeriod19_fin_certificate` non dipende da alcun assioma.

Output grezzo: `checks/axioms.log`; manifest: `checks/declarations.json`; riepilogo: `checks/axioms-summary.json`.
La tabella completa è nella sezione 8.

## 3. Test indipendenti

```bash
python3 Collatz/Level7_PenultimateBridge/work/independent_checks.py
```

Exit `0`; log `checks/independent-checks.log`. Il programma project-owned reimplementa le definizioni e non legge il
codice Lean.

| Copertura | Controlli |
|---|---:|
| Coppie affini con gap positivo, `S=0` incluso | 129 |
| Casi non banali `3≤n≤572`, `1≤k≤19` | 10.830 |
| Casi positivi totali `1≤n≤572`, `1≤k≤19` | 10.868 |
| Prefissi bit `1≤n≤128`, `0≤k≤16` | 2.176 |
| Esempi razionali del bound normalizzato | 109 |
| Membri della famiglia astratta `3≤t≤100` | 98 |
| Starting value Carry `3≤n≤1000` | 998 |
| Totale assertion, inclusi anchor | **15.299** |

Il cutoff 572 è verificato come ottimale e il candidato 573 è respinto. I soli 18 ritorni nella scansione positiva sono
a `1,2` e tempi pari. I test coprono `E≤O`, la coda Baker esponente uno, il segno al denominatore 19 e zero come
controesempio al block bound. Sono finiti e non vengono estesi oltre i range dichiarati.

## 4. Revisione Ultramath

Lo swarm iniziale `smxxkpnol`, otto membri `moonshotai/kimi-k3.1-pro`, è terminato **solved**. Tutti gli otto report
sono stati letti e ricompilati personalmente con `-DwarningAsError=true`:

- bound sharp e famiglia infinita;
- cutoff affine/orbita ottimale e kernel fino a 19;
- Carry, bit, boundedness ed equivalenza Level 8;
- architettura a due campi e cicli da Level 8;
- API autonoma e separazione affine/orbita;
- fonti Matveev/Rhin e confronto same-witness;
- audit avversariale completo dell'equivalenza del pacchetto.

L'audit finale del file integrato, `smxxm2pte`, tre membri, è riportato in `checks/11-model.md` dopo il verdetto del
coordinatore.

## 5. Fonti e loro limiti

`work/BakerRhinSources.md` contiene l'audit completo. Punti verificati:

- E. M. Matveev, *Izvestiya: Mathematics* 64:6 (2000), DOI `10.1070/IM2000v064n06ABEH000314`, Corollario 2.3:
  lower bound esponenziale con condizioni di nonvanishing e altezze ammissibili;
- roadmap Tau Ceti `EffectiveDiophantineMethods`, pin `784cd2cc…`, per il calcolo `8·10^8`: non una costante
  ricalcolata qui da Baker;
- Simons–de Weger v1.44 (2010), §5 Lemma 12, per l'applicazione di Rhin e la normalizzazione da odd count a periodo;
- Georges Rhin (1987), DOI `10.1007/978-1-4757-4267-1_11`: il testo originale non è dichiarato letto, perché il
  collegamento conduce a un endpoint di autorizzazione;
- Alan Baker (1968), DOI `10.1112/S0025579300002588`: full text non letto, nessuna costante attribuita direttamente.

Le conversioni Lean sono algebriche e condizionate a input espliciti. Nessun risultato bibliografico è importato come
prova, né usato per colmare `SharpCorrectionComparison`.

## 6. Controlli Siege

Il gate restituisce:

```text
PROVED #11. The argument was checked by: lean, model.
  self: PASS: lettura della copia pulita, algebra, quantificatori, tutti i casi, adapter e confini aperti; nessun gap trovato
  compute: PASS: 15299 assertion indipendenti su 129 dati affini, 10830 orbite, 2176 prefissi bit, sharp bounds, famiglia e Carry
  lean: PASS: build diretta zero warning, Collatz 8713 job, completa 8725 job, 245/245 report standard e tipi confrontati
  model: PASS: tre audit integrati accettati dopo riesecuzione; corretto il parsing attributi e verificati 182/182 teoremi piu' cross-level
```

Sono registrati:

- `checks/11-proof.md`: copia pulita dell'enunciato e dell'argomento;
- `checks/11-read.md`: lettura `self`, non indipendente;
- `checks/11-compute.md`: ricomputazione finita;
- `checks/11-lean.md`: build, tipi e assiomi;
- `checks/11-model.md`: tre audit integrati da altri modelli.

Nessun controllo richiesto dal profilo adottato è stato saltato. Output: `checks/siege-gate.log`; inserimenti append-only:
`checks/ledger-commands.log`. Il gate certifica il modulo consegnato, non l'entry aperta #3 o l'indipendenza dei due
principi.

Comando:

```bash
python3 .skill/siege-workflow/scripts/ledger.py gate Collatz/Level7_PenultimateBridge
```

## 7. Limiti e riproducibilità

- `EffectiveBakerLogLinearBound` non implica da solo, nel modulo, `OnlyTrivialPositiveCycles`. L'entry #3 resta aperta
  e non è una dipendenza del goal finale.
- `SharpCorrectionComparison` è un input aperto sullo stesso testimone effettivo; non è derivato da Matveev/Rhin o dal
  bound di correzione.
- La famiglia `(3,2t,t)` è un controesempio all'inferenza affine, non un ciclo di Collatz.
- `CarryOverflowNonPersistence ↔ Level8` e `PenultimateCollatzBridge ↔ EffectiveBakerLogLinearBound ∧ Level8` sono
  dimostrati esplicitamente. Il teorema centrale usa Carry e non stabilisce indipendenza/minimalità.
- I cinque obblighi costruiti sono del vecchio Level 7/Lyapunov, non cinque campi del Level 6 input. Le esclusioni
  ciclo seguono da Carry→Level8, non dal lower bound Baker.
- Il certificato finito vale per `1≤k≤19`, non per periodi arbitrari o grandi periodi con denominatore ridotto piccolo.
- `E≤O` è una compensazione sul prefisso, non un certificato asintotico di discesa.
- La rigidità dei prefissi non è dimostrata da Carry: è semplicemente superflua nella riduzione diretta.
- Zero non raggiunge `1`; `n=1` usa tempo zero e `n=2` un passo.

Il controllo `checks/idempotence.log`, exit `0`, confronta byte per byte prima e dopo una seconda esecuzione:

```text
PASS: assembler is byte-idempotent
PASS: axiom generator and manifest are byte-idempotent
PASS: complete axiom-table updater is byte-idempotent
```

Per rigenerare la tabella assiomatica dal log reale:

```bash
python3 Collatz/Level7_PenultimateBridge/work/update_axiom_table.py
```

Per verificare gli hash, dalla directory di questo livello:

```bash
sha256sum -c checks/SHA256SUMS
```

## 8. Tabella completa `#print axioms`

Ogni riga riporta una delle 245 dichiarazioni pubbliche e gli assiomi dell'output reale. “Nessuno” significa
`does not depend on any axioms`. “Riga” è la posizione nel modulo integrato verificato.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Tipo | Riga | Assiomi |
|---:|---|---|---:|---|
| 1 | `CollatzPenultimateBit.acceleratedStep` | def | 35 | Nessuno |
| 2 | `CollatzPenultimateBit.acceleratedOrbit` | def | 39 | Nessuno |
| 3 | `CollatzPenultimateBit.acceleratedOrbit_zero` | theorem | 41 | Nessuno |
| 4 | `CollatzPenultimateBit.acceleratedOrbit_succ` | theorem | 43 | propext, Quot.sound |
| 5 | `CollatzPenultimateBit.cycleOdds` | def | 48 | Nessuno |
| 6 | `CollatzPenultimateBit.cycleOdds_zero` | theorem | 52 | Nessuno |
| 7 | `CollatzPenultimateBit.IsOddNonoverflow` | def | 55 | propext, Quot.sound |
| 8 | `CollatzPenultimateBit.isOddNonoverflowDecidable` | instance | 58 | propext, Quot.sound |
| 9 | `CollatzPenultimateBit.oddNonoverflows` | def | 63 | propext, Quot.sound |
| 10 | `CollatzPenultimateBit.oddNonoverflows_zero` | theorem | 67 | propext, Quot.sound |
| 11 | `CollatzPenultimateBit.AllOddOverflow` | def | 70 | propext, Quot.sound |
| 12 | `CollatzPenultimateBit.NoOddOverflow` | def | 75 | propext, Quot.sound |
| 13 | `CollatzPenultimateBit.acceleratedStep_pos` | theorem | 81 | propext, Quot.sound |
| 14 | `CollatzPenultimateBit.acceleratedOrbit_pos` | theorem | 85 | propext, Quot.sound |
| 15 | `CollatzPenultimateBit.two_mul_acceleratedStep_of_even` | theorem | 93 | propext, Quot.sound |
| 16 | `CollatzPenultimateBit.two_mul_acceleratedStep_of_odd` | theorem | 101 | propext, Quot.sound |
| 17 | `CollatzPenultimateBit.size_acceleratedStep_add_one_of_even_pos` | theorem | 110 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzPenultimateBit.lt_acceleratedStep_of_odd` | theorem | 127 | propext, Quot.sound |
| 19 | `CollatzPenultimateBit.size_acceleratedStep_bounds_of_odd_pos` | theorem | 133 | propext, Classical.choice, Quot.sound |
| 20 | `CollatzPenultimateBit.size_acceleratedStep_of_odd_overflow` | theorem | 150 | propext, Classical.choice, Quot.sound |
| 21 | `CollatzPenultimateBit.size_acceleratedStep_of_odd_nonoverflow` | theorem | 163 | propext, Classical.choice, Quot.sound |
| 22 | `CollatzPenultimateBit.cycleOdds_succ_of_even` | theorem | 177 | propext |
| 23 | `CollatzPenultimateBit.cycleOdds_succ_of_odd` | theorem | 182 | propext |
| 24 | `CollatzPenultimateBit.oddNonoverflows_succ_of_even` | theorem | 187 | propext, Quot.sound |
| 25 | `CollatzPenultimateBit.oddNonoverflows_succ_of_overflow` | theorem | 195 | propext, Quot.sound |
| 26 | `CollatzPenultimateBit.oddNonoverflows_succ_of_nonoverflow` | theorem | 205 | propext, Quot.sound |
| 27 | `CollatzPenultimateBit.size_orbit_balance` | theorem | 218 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzPenultimateBit.size_orbit_add_k_le` | theorem | 245 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzPenultimateBit.oddNonoverflows_eq_zero_iff_allOddOverflow` | theorem | 251 | propext, Quot.sound |
| 30 | `CollatzPenultimateBit.size_orbit_add_k_eq_iff_allOddOverflow` | theorem | 288 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzPenultimateBit.size_orbit_add_k_eq_of_allOddOverflow` | theorem | 296 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzPenultimateBit.oddNonoverflows_eq_cycleOdds_of_noOddOverflow` | theorem | 303 | propext, Quot.sound |
| 33 | `CollatzPenultimateBit.size_orbit_add_k_eq_of_noOddOverflow` | theorem | 322 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzPenultimateBit.test_zero_time` | theorem | 331 | propext, Quot.sound |
| 35 | `CollatzPenultimateBit.test_zero_counterexample` | theorem | 341 | propext, Quot.sound |
| 36 | `CollatzPenultimateBit.test_one_allOddOverflow` | theorem | 347 | propext, Quot.sound |
| 37 | `CollatzPenultimateBit.test_nine_noOddOverflow` | theorem | 358 | propext, Quot.sound |
| 38 | `CollatzPenultimateBit.test_nine_two_steps` | theorem | 369 | propext, Quot.sound |
| 39 | `CollatzLevel7Carry.acceleratedStep` | def | 404 | Nessuno |
| 40 | `CollatzLevel7Carry.acceleratedOrbit` | def | 408 | Nessuno |
| 41 | `CollatzLevel7Carry.acceleratedOrbit_zero` | theorem | 410 | Nessuno |
| 42 | `CollatzLevel7Carry.acceleratedOrbit_succ` | theorem | 412 | propext, Quot.sound |
| 43 | `CollatzLevel7Carry.cycleOdds` | def | 417 | Nessuno |
| 44 | `CollatzLevel7Carry.cycleOdds_zero` | theorem | 421 | Nessuno |
| 45 | `CollatzLevel7Carry.BlockBitBound` | def | 424 | propext, Quot.sound |
| 46 | `CollatzLevel7Carry.NoPositiveTimeSizeDecrease` | def | 429 | propext, Quot.sound |
| 47 | `CollatzLevel7Carry.size_lt_of_add_le_of_two_mul_lt` | theorem | 433 | propext, Quot.sound |
| 48 | `CollatzLevel7Carry.size_orbit_lt_of_two_mul_odds_lt` | theorem | 439 | propext, Quot.sound |
| 49 | `CollatzLevel7Carry.prefix_odds_lower_bound` | theorem | 446 | propext, Quot.sound |
| 50 | `CollatzLevel7Carry.prefix_nonoverflow_balance` | theorem | 456 | propext, Quot.sound |
| 51 | `CollatzLevel7Carry.even_steps_le_odd_overflows_of_balance` | theorem | 468 | propext, Quot.sound |
| 52 | `CollatzLevel7Carry.lt_of_size_lt_size` | theorem | 478 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzLevel7Carry.CarryOverflowNonPersistence` | def | 485 | propext, Quot.sound |
| 54 | `CollatzLevel7Carry.BoundedOrbit` | def | 491 | Nessuno |
| 55 | `CollatzLevel7Carry.EveryPositiveOrbitBounded` | def | 495 | Nessuno |
| 56 | `CollatzLevel7Carry.StrictDescent` | def | 499 | Nessuno |
| 57 | `CollatzLevel7Carry.ReachesOne` | def | 503 | Nessuno |
| 58 | `CollatzLevel7Carry.Level8_CompleteCollatzConjecture` | def | 507 | Nessuno |
| 59 | `CollatzLevel7Carry.iterate_pos` | theorem | 511 | propext, Quot.sound |
| 60 | `CollatzLevel7Carry.acceleratedStep_pos` | theorem | 520 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzLevel7Carry.acceleratedOrbit_pos` | theorem | 527 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzLevel7Carry.acceleratedStep_two` | theorem | 531 | propext |
| 63 | `CollatzLevel7Carry.reachesOne_two` | theorem | 535 | propext |
| 64 | `CollatzLevel7Carry.reachesOne_one` | theorem | 539 | Nessuno |
| 65 | `CollatzLevel7Carry.large_descent_of_carryOverflowNonPersistence` | theorem | 543 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzLevel7Carry.strictDescent_of_carryOverflowNonPersistence` | theorem | 556 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzLevel7Carry.boundedOrbit_of_period` | theorem | 566 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzLevel7Carry.boundedOrbit_of_reaches_bounded` | theorem | 576 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzLevel7Carry.accelerated_one_bounded` | theorem | 592 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzLevel7Carry.boundedOrbit_of_strictDescent` | theorem | 597 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzLevel7Carry.carryOverflowNonPersistence_bounded` | theorem | 622 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzLevel7Carry.reachesOne_of_strictDescent` | theorem | 632 | propext, Quot.sound |
| 73 | `CollatzLevel7Carry.carryOverflowNonPersistence_implies_level8` | theorem | 652 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzLevel7Carry.carryOverflowNonPersistence_of_level8` | theorem | 663 | propext, Quot.sound |
| 75 | `CollatzLevel7Carry.carryOverflowNonPersistence_iff_level8` | theorem | 681 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzLevel7Carry.abstractOverflowValue` | def | 695 | propext |
| 77 | `CollatzLevel7Carry.abstractOverflowOdds` | def | 698 | Nessuno |
| 78 | `CollatzLevel7Carry.abstractOverflowValue_zero` | theorem | 700 | propext |
| 79 | `CollatzLevel7Carry.abstractOverflow_balance` | theorem | 704 | propext, Quot.sound |
| 80 | `CollatzLevel7Carry.abstractOverflow_prefix_density` | theorem | 712 | propext, Quot.sound |
| 81 | `CollatzLevel7Carry.abstractOverflow_no_descent` | theorem | 719 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzLevel7Carry.abstractOverflow_balance_density_not_descent` | theorem | 734 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzPenultimateBridge.acceleratedStep` | def | 771 | Nessuno |
| 84 | `CollatzPenultimateBridge.acceleratedOrbit` | def | 775 | Nessuno |
| 85 | `CollatzPenultimateBridge.acceleratedOrbit_zero` | theorem | 777 | Nessuno |
| 86 | `CollatzPenultimateBridge.acceleratedOrbit_succ` | theorem | 779 | propext, Quot.sound |
| 87 | `CollatzPenultimateBridge.BoundedOrbit` | def | 784 | Nessuno |
| 88 | `CollatzPenultimateBridge.EveryPositiveOrbitBounded` | def | 788 | Nessuno |
| 89 | `CollatzPenultimateBridge.ReachesOne` | def | 792 | Nessuno |
| 90 | `CollatzPenultimateBridge.PositivePeriodicPoint` | def | 796 | Nessuno |
| 91 | `CollatzPenultimateBridge.OnlyTrivialPositiveCycles` | def | 800 | Nessuno |
| 92 | `CollatzPenultimateBridge.StrictDescent` | def | 804 | Nessuno |
| 93 | `CollatzPenultimateBridge.Level8_CompleteCollatzConjecture` | def | 808 | Nessuno |
| 94 | `CollatzPenultimateBridge.FinitePositiveCycleExclusion` | def | 813 | Nessuno |
| 95 | `CollatzPenultimateBridge.LargePositiveCycleExclusion` | def | 818 | Nessuno |
| 96 | `CollatzPenultimateBridge.EffectiveBakerLogLinearBound` | structure | 825 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzPenultimateBridge.CarryOverflowNonPersistence` | def | 837 | propext, Quot.sound |
| 98 | `CollatzPenultimateBridge.PenultimateCollatzBridge` | structure | 843 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzPenultimateBridge.lt_of_size_lt` | theorem | 848 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzPenultimateBridge.strictDescent_of_carryOverflowNonPersistence` | theorem | 856 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzPenultimateBridge.iterate_pos` | theorem | 869 | propext, Quot.sound |
| 102 | `CollatzPenultimateBridge.acceleratedStep_pos` | theorem | 878 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzPenultimateBridge.acceleratedStep_zero` | theorem | 884 | propext |
| 104 | `CollatzPenultimateBridge.acceleratedStep_one` | theorem | 887 | propext |
| 105 | `CollatzPenultimateBridge.acceleratedStep_two` | theorem | 890 | propext |
| 106 | `CollatzPenultimateBridge.acceleratedOrbit_pos` | theorem | 894 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzPenultimateBridge.reachesOne_of_strictDescent` | theorem | 901 | propext, Quot.sound |
| 108 | `CollatzPenultimateBridge.level8_of_carry` | theorem | 921 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzPenultimateBridge.carry_of_level8` | theorem | 930 | propext, Quot.sound |
| 110 | `CollatzPenultimateBridge.carry_iff_level8` | theorem | 944 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzPenultimateBridge.level7_penultimate_implies_level8` | theorem | 951 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzPenultimateBridge.exists_lt_iterate_eq_of_boundedOrbit` | theorem | 957 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzPenultimateBridge.boundedOrbit_meets_positive_period` | theorem | 966 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzPenultimateBridge.boundedOrbit_of_period` | theorem | 975 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzPenultimateBridge.accelerated_one_bounded` | theorem | 985 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzPenultimateBridge.boundedOrbit_of_reaches_bounded` | theorem | 991 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzPenultimateBridge.boundedOrbit_of_reachesOne` | theorem | 1007 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzPenultimateBridge.boundedOrbit_of_strictDescent` | theorem | 1012 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzPenultimateBridge.everyPositiveOrbitBounded_of_carry` | theorem | 1036 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzPenultimateBridge.penultimate_bounded` | theorem | 1045 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzPenultimateBridge.reachesOne_of_boundedOrbit` | theorem | 1052 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzPenultimateBridge.level8_of_carry_and_cycles` | theorem | 1066 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzPenultimateBridge.accelerated_orbit_one_eq_one_or_two` | theorem | 1076 | propext, Quot.sound |
| 124 | `CollatzPenultimateBridge.onlyTrivialPositiveCycles_of_level8` | theorem | 1089 | propext, Quot.sound |
| 125 | `CollatzPenultimateBridge.level8_iff_cycles_of_carry` | theorem | 1120 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzPenultimateBridge.onlyTrivialPositiveCycles_of_finite_and_large` | theorem | 1127 | propext, Quot.sound |
| 127 | `CollatzPenultimateBridge.onlyTrivialPositiveCycles_of_baker_and_large` | theorem | 1140 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzPenultimateBridge.level8_of_penultimate_and_cycles` | theorem | 1148 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzPenultimateBridge.level8_of_penultimate_and_large` | theorem | 1156 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzPenultimateBridge.level8_iff_cycles_of_penultimate` | theorem | 1165 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzPenultimateBridge.reachesOne_one` | theorem | 1171 | Nessuno |
| 132 | `CollatzPenultimateBridge.reachesOne_two` | theorem | 1174 | propext |
| 133 | `CollatzPenultimateBridge.acceleratedOrbit_zero_start` | theorem | 1179 | propext |
| 134 | `CollatzPenultimateBridge.zero_never_reachesOne` | theorem | 1182 | propext |
| 135 | `CollatzLevel7FiniteKernel.acceleratedStep` | def | 1209 | Nessuno |
| 136 | `CollatzLevel7FiniteKernel.acceleratedOrbit` | def | 1213 | Nessuno |
| 137 | `CollatzLevel7FiniteKernel.acceleratedOrbit_zero` | theorem | 1215 | Nessuno |
| 138 | `CollatzLevel7FiniteKernel.acceleratedOrbit_succ` | theorem | 1217 | propext, Quot.sound |
| 139 | `CollatzLevel7FiniteKernel.cycleOdds` | def | 1222 | Nessuno |
| 140 | `CollatzLevel7FiniteKernel.cycleCorrection` | def | 1227 | propext |
| 141 | `CollatzLevel7FiniteKernel.cycleOdds_zero` | theorem | 1233 | Nessuno |
| 142 | `CollatzLevel7FiniteKernel.cycleCorrection_zero` | theorem | 1235 | propext |
| 143 | `CollatzLevel7FiniteKernel.cycleOdds_succ_of_even` | theorem | 1237 | propext |
| 144 | `CollatzLevel7FiniteKernel.cycleOdds_succ_of_odd` | theorem | 1242 | propext |
| 145 | `CollatzLevel7FiniteKernel.cycleCorrection_succ_of_even` | theorem | 1247 | propext |
| 146 | `CollatzLevel7FiniteKernel.cycleCorrection_succ_of_odd` | theorem | 1252 | propext |
| 147 | `CollatzLevel7FiniteKernel.two_pow_mul_orbit_eq_three_pow_mul_add_correction` | theorem | 1258 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzLevel7FiniteKernel.cycle_eq_add` | theorem | 1294 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzLevel7FiniteKernel.cycleOdds_le` | theorem | 1299 | propext |
| 150 | `CollatzLevel7FiniteKernel.cycleCorrection_scaled_bound` | theorem | 1310 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzLevel7FiniteKernel.AffineCycleData` | def | 1341 | propext |
| 152 | `CollatzLevel7FiniteKernel.affine_cycle_le_572_of_period_le_19` | theorem | 1347 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzLevel7FiniteKernel.affineCycleData_of_cycle` | theorem | 1357 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzLevel7FiniteKernel.cycle_le_572_of_period_le_19` | theorem | 1363 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzLevel7FiniteKernel.smallPeriod19_fin_certificate` | theorem | 1371 | Nessuno |
| 156 | `CollatzLevel7FiniteKernel.no_cycle_of_three_le_of_period_le_19` | theorem | 1379 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzLevel7FiniteKernel.trivial_cycle_witnesses_preserved` | theorem | 1390 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzLevel7FiniteKernel.eq_one_or_two_of_cycle_of_period_le_19` | theorem | 1397 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzLevel7FiniteKernel.affine_countermodel_3_5_3_15` | theorem | 1406 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzLevel7FiniteKernel.affine_countermodel_actual_orbit` | theorem | 1410 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzLevel7FiniteKernel.affine_countermodel_actual_parameters` | theorem | 1414 | propext, Quot.sound |
| 162 | `CollatzLevel7FiniteKernel.affine_bound_sharp_witness` | theorem | 1420 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzLevel7FiniteKernel.affine_bound_sharp_failure` | theorem | 1425 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzLevel7FiniteKernel.denominator_19_ratio` | theorem | 1429 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzLevel7FiniteKernel.denominator_19_ratio_has_negative_gap` | theorem | 1435 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzLevel7FiniteKernel.cycleOdds_le_11_of_period_19` | theorem | 1440 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzLevel7SharpDelta.logDelta` | def | 1466 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzLevel7SharpDelta.exponent_lt_of_three_pow_lt_two_pow` | theorem | 1471 | propext, Quot.sound |
| 169 | `CollatzLevel7SharpDelta.cycle_equation_real` | theorem | 1479 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzLevel7SharpDelta.correction_bound_real` | theorem | 1490 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzLevel7SharpDelta.scaled_gap_bound` | theorem | 1500 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzLevel7SharpDelta.normalized_gap_le` | theorem | 1512 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzLevel7SharpDelta.normalized_gap_le_quarter` | theorem | 1524 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzLevel7SharpDelta.normalized_gap_le_iff_correction_real` | theorem | 1541 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzLevel7SharpDelta.correction_bound_of_normalized_gap_le` | theorem | 1555 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzLevel7SharpDelta.normalized_gap_eq_iff_correction_real` | theorem | 1566 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzLevel7SharpDelta.logDelta_eq_log_ratio` | theorem | 1579 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzLevel7SharpDelta.logDelta_le_log_one_add` | theorem | 1585 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzLevel7SharpDelta.logDelta_le_log_quarter` | theorem | 1602 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzLevel7SharpDelta.logDelta_le_log_two_pow_add_three_div_four` | theorem | 1619 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzLevel7SharpDelta.logDelta_eq_log_one_add_of_correction_eq` | theorem | 1631 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzLevel7SharpDelta.logDelta_pos_of_three_pow_lt_two_pow` | theorem | 1648 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzLevel7SharpDelta.logDelta_lt_linear` | theorem | 1657 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzLevel7SharpDelta.logDelta_lt_two_pow_sub_one_div_four` | theorem | 1685 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzLevel7SharpDelta.logDelta_lt_two_pow_div_four` | theorem | 1700 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzLevel7SharpDelta.degenerate_zero_data` | theorem | 1712 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzLevel7Countermodels.delta` | def | 1731 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzLevel7Countermodels.delta_le_sharp_upper` | theorem | 1736 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzLevel7Countermodels.delta_le_sharp_upper_nat` | theorem | 1772 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzLevel7Countermodels.correction_iff_sharp_upper_at_three` | theorem | 1788 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzLevel7Countermodels.familyC` | def | 1819 | propext |
| 192 | `CollatzLevel7Countermodels.three_pow_le_four_pow` | theorem | 1821 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzLevel7Countermodels.familyC_add` | theorem | 1824 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzLevel7Countermodels.family_power_gap` | theorem | 1829 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzLevel7Countermodels.four_mul_four_pow_le_six_pow` | theorem | 1834 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzLevel7Countermodels.family_correction_key` | theorem | 1844 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzLevel7Countermodels.family_cycle_eq` | theorem | 1853 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzLevel7Countermodels.family_correction_bound` | theorem | 1864 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzLevel7Countermodels.family_delta` | theorem | 1878 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzLevel7Countermodels.one_fifth_lt_log_four_div_three` | theorem | 1889 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzLevel7Countermodels.family_baker_exponent_one` | theorem | 1900 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzLevel7Countermodels.exists_family_tail_baker` | theorem | 1915 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzLevel7Countermodels.family_abstract_data` | theorem | 1937 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzLevel7Countermodels.family_delta_le_sharp_upper` | theorem | 1946 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzLevel7BakerRhinAudit.logGap` | def | 1978 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzLevel7BakerRhinAudit.EffectiveBakerLogLinearTail` | def | 1983 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzLevel7BakerRhinAudit.ExponentialTwoLogBound` | def | 1990 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzLevel7BakerRhinAudit.OddCountPolynomialBound` | def | 1996 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzLevel7BakerRhinAudit.exp_neg_mul_one_add_log` | theorem | 2003 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzLevel7BakerRhinAudit.logGap_pos_of_pow` | theorem | 2011 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzLevel7BakerRhinAudit.renormalize_oddCount` | theorem | 2021 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzLevel7BakerRhinAudit.effectiveTail_of_exponential` | theorem | 2041 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzLevel7BakerRhinAudit.effectiveTail_of_matveev_eight_eight` | theorem | 2057 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzLevel7BakerRhinAudit.effectiveTail_of_oddCount` | theorem | 2064 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzLevel7BakerRhinAudit.rhin_normalizing_constant` | theorem | 2090 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzLevel7BakerRhinAudit.SameWitnessComparison` | def | 2101 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzLevel7BakerRhinAudit.SharpLinearUpper` | def | 2108 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzLevel7BakerRhinAudit.SharpCorrectionComparison` | def | 2114 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzLevel7BakerRhinAudit.no_gap_of_sameWitnessComparison` | theorem | 2120 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzPenultimateBridge.cycleLogForm` | abbrev | 2140 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzPenultimateBridge.cycleLogForm_le_sharp_upper` | theorem | 2145 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzPenultimateBridge.cycleLogForm_lt_sharp_linear` | theorem | 2154 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzPenultimateBridge.carry_acceleratedStep_eq` | theorem | 2162 | propext, Quot.sound |
| 224 | `CollatzPenultimateBridge.carry_acceleratedOrbit_eq` | theorem | 2168 | propext, Quot.sound |
| 225 | `CollatzPenultimateBridge.carry_cycleOdds_eq` | theorem | 2174 | propext, Quot.sound |
| 226 | `CollatzPenultimateBridge.carry_blockBitBound` | theorem | 2184 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzPenultimateBridge.carry_size_orbit_balance` | theorem | 2192 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzPenultimateBridge.finite_acceleratedStep_eq` | theorem | 2200 | propext, Quot.sound |
| 229 | `CollatzPenultimateBridge.finite_acceleratedOrbit_eq` | theorem | 2206 | propext, Quot.sound |
| 230 | `CollatzPenultimateBridge.finitePositiveCycleExclusion_19` | theorem | 2213 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzPenultimateBridge.onlyTrivialPositiveCycles_of_penultimate` | theorem | 2221 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzPenultimateBridge.penultimateCollatzBridge_iff` | theorem | 2229 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzPenultimateBridge.cesaroMean` | def | 2241 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzPenultimateBridge.thetaCrit` | def | 2244 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzPenultimateBridge.HasOddFrequencyLimSupBelow` | def | 2246 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzPenultimateBridge.NoOddOverflowOrbit` | def | 2250 | propext, Quot.sound |
| 237 | `CollatzPenultimateBridge.ClosedPeriodRatio` | def | 2255 | Nessuno |
| 238 | `CollatzPenultimateBridge.IsLogTwoDivLogThreeConvergent` | def | 2259 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzPenultimateBridge.ConvergentPeriodicPoint` | def | 2263 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzPenultimateBridge.SmallHeightPeriodicPoint` | def | 2267 | Nessuno |
| 241 | `CollatzPenultimateBridge.SmallHeightResidualCycleExclusion` | def | 2271 | Nessuno |
| 242 | `CollatzPenultimateBridge.ConvergentCycleExclusion` | def | 2274 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzPenultimateBridge.NonconvergentResidualCycleExclusion` | def | 2278 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzPenultimateBridge.LegacyCycleLyapunovObligations` | structure | 2285 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzPenultimateBridge.legacyObligations_of_penultimate` | theorem | 2298 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
