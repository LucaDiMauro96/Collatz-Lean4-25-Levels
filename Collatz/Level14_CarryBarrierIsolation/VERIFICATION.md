# Verification — Level 14 Carry Barrier Isolation

## Identità del sorgente

- File: `Collatz/Level14_CarryBarrierIsolation/CollatzCarryBarrier.lean`.
- Lunghezza: 2675 linee.
- SHA-256: `d32a97074f569f72b6ae5d77bac0e1b5066782c0fb04fb0d73d75988b04f3556`.
- Solo `import Mathlib`; `set_option warningAsError true`.
- `set_option maxRecDepth 100000` consente la riduzione annidata ordinaria dei chunk; non salta il kernel.

## Stato delle build

- Standalone integrato `work/integration/verify_release.sh`: PASS, 175.45 secondi, zero errori/warning, 352/352 assiomi standard.
- Compilazione diretta `lake env lean`: PASS, 175.28 secondi, zero errori/warning.
- `lake build Collatz`: PASS, 8721 job, 180.91 secondi, zero errori/warning.
- `lake build`: PASS, 8733 job, 2.40 secondi, zero errori/warning.
- Audit installato `checks/release/Axioms.lean`: PASS, 352/352 rapporti, 2.69 secondi.

## Audit statico e copertura

- 352 dichiarazioni pubbliche; zero private; zero nomi con apostrofo.
- Cinque attributi `simp`: `popCount_zero`, `popCount_bit`, `bitIslands_zero`, `popCount_two_mul`, `popCount_two_mul_add_one`.
- 127 chunk ordinari: 125 da 129 e 2 da 128; 16.381 testimoni consecutivi da 3 a 16383.
- 136 siti `decide`: 127 check di chunk, un check per riga nel checker, sei anchor numerici e due piccole condizioni aritmetiche. Nessun `decide` globale nella composizione o nel teorema finale.
- Nessun `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, assioma custom o `debug.skipKernelTC` nel codice attivo.
- Audit numerico indipendente: 3.194.850 tempi candidati; 303 righe complete per 19, 27 e 850; nessun CSV usato come premessa del teorema Lean.

## Tabella completa degli assiomi

Ogni riga seguente deriva da un reale `#print axioms` eseguito sul modulo installato. «Nessuno» indica che il comando `does not depend on any axioms`; tutte le altre dipendenze ammesse sono sottoinsiemi di `propext`, `Classical.choice`, `Quot.sound`.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Attributi | Tipo | Riga | Assiomi |
|---:|---|---|---|---:|---|
| 1 | `Nat.popCount` | — | def | 20 | propext, Quot.sound |
| 2 | `CollatzCarryBarrier.carry` | — | def | 32 | propext |
| 3 | `CollatzCarryBarrier.positional_cut` | — | theorem | 35 | propext |
| 4 | `CollatzCarryBarrier.carry_le_two` | — | theorem | 40 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzCarryBarrier.carry_eq_zero_or_one_or_two` | — | theorem | 45 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzCarryBarrier.three_mul_add_one_positional_cut` | — | theorem | 51 | propext |
| 7 | `CollatzCarryBarrier.three_mul_add_one_positional_cut_direct` | — | theorem | 66 | propext |
| 8 | `CollatzCarryBarrier.three_mul_add_one_div_two_pow` | — | theorem | 73 | propext, Quot.sound |
| 9 | `CollatzCarryBarrier.three_mul_add_one_mod_two_pow` | — | theorem | 90 | propext |
| 10 | `CollatzCarryBarrier.carry_mem_zero_one_two` | — | theorem | 105 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzCarryBarrier.odd_carry_le_two` | — | theorem | 111 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzCarryBarrier.odd_positional_cut` | — | theorem | 116 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzCarryBarrier.carry_eq_two_of_odd_at_one` | — | theorem | 126 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzCarryBarrier.affine_carry_le_two` | — | theorem | 131 | propext, Quot.sound |
| 15 | `CollatzCarryBarrier.affine_low_block_lt` | — | theorem | 141 | propext, Quot.sound |
| 16 | `CollatzCarryBarrier.affine_positional_cut` | — | theorem | 154 | propext |
| 17 | `CollatzCarryBarrier.affine_high_div_four` | — | theorem | 170 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzCarryBarrier.double_zero_blocks_carry_cascade` | — | theorem | 188 | propext, Classical.choice, Quot.sound |
| 19 | `CollatzCarryBarrier.double_zero_blocks_carry_cascade_shifted` | — | theorem | 221 | propext, Classical.choice, Quot.sound |
| 20 | `CollatzCarryBarrier.double_zero_high_testBit_independent` | — | theorem | 229 | propext, Classical.choice, Quot.sound |
| 21 | `CollatzCarryBarrier.acceleratedStep` | — | def | 239 | propext, Classical.choice, Quot.sound |
| 22 | `CollatzCarryBarrier.acceleratedOrbit` | — | def | 243 | propext, Classical.choice, Quot.sound |
| 23 | `CollatzCarryBarrier.bitIslands` | — | def | 246 | propext, Quot.sound |
| 24 | `CollatzCarryBarrier.barrierPotential` | — | def | 249 | propext, Quot.sound |
| 25 | `CollatzCarryBarrier.GoodAt` | — | def | 253 | propext, Classical.choice, Quot.sound |
| 26 | `CollatzCarryBarrier.decidableGoodAt` | — | instance | 257 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzCarryBarrier.checkChunk` | — | def | 262 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzCarryBarrier.ChunkValid` | — | def | 267 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzCarryBarrier.checkChunk_sound` | — | theorem | 271 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzCarryBarrier.ChunkValid.in_range` | — | theorem | 279 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzCarryBarrier.totalLength` | — | def | 297 | Nessuno |
| 32 | `CollatzCarryBarrier.ChunksValid` | — | def | 302 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzCarryBarrier.ChunksValid.in_range` | — | theorem | 306 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzCarryBarrier.chunk000` | — | def | 329 | Nessuno |
| 35 | `CollatzCarryBarrier.chunk000_check` | — | theorem | 340 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzCarryBarrier.chunk001` | — | def | 342 | Nessuno |
| 37 | `CollatzCarryBarrier.chunk001_check` | — | theorem | 353 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzCarryBarrier.chunk002` | — | def | 355 | Nessuno |
| 39 | `CollatzCarryBarrier.chunk002_check` | — | theorem | 366 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzCarryBarrier.chunk003` | — | def | 368 | Nessuno |
| 41 | `CollatzCarryBarrier.chunk003_check` | — | theorem | 379 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzCarryBarrier.chunk004` | — | def | 381 | Nessuno |
| 43 | `CollatzCarryBarrier.chunk004_check` | — | theorem | 392 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzCarryBarrier.chunk005` | — | def | 394 | Nessuno |
| 45 | `CollatzCarryBarrier.chunk005_check` | — | theorem | 405 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzCarryBarrier.chunk006` | — | def | 407 | Nessuno |
| 47 | `CollatzCarryBarrier.chunk006_check` | — | theorem | 418 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzCarryBarrier.chunk007` | — | def | 420 | Nessuno |
| 49 | `CollatzCarryBarrier.chunk007_check` | — | theorem | 431 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzCarryBarrier.chunk008` | — | def | 433 | Nessuno |
| 51 | `CollatzCarryBarrier.chunk008_check` | — | theorem | 444 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzCarryBarrier.chunk009` | — | def | 446 | Nessuno |
| 53 | `CollatzCarryBarrier.chunk009_check` | — | theorem | 457 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzCarryBarrier.chunk010` | — | def | 459 | Nessuno |
| 55 | `CollatzCarryBarrier.chunk010_check` | — | theorem | 470 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzCarryBarrier.chunk011` | — | def | 472 | Nessuno |
| 57 | `CollatzCarryBarrier.chunk011_check` | — | theorem | 483 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzCarryBarrier.chunk012` | — | def | 485 | Nessuno |
| 59 | `CollatzCarryBarrier.chunk012_check` | — | theorem | 496 | propext, Classical.choice, Quot.sound |
| 60 | `CollatzCarryBarrier.chunk013` | — | def | 498 | Nessuno |
| 61 | `CollatzCarryBarrier.chunk013_check` | — | theorem | 509 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzCarryBarrier.chunk014` | — | def | 511 | Nessuno |
| 63 | `CollatzCarryBarrier.chunk014_check` | — | theorem | 522 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzCarryBarrier.chunk015` | — | def | 524 | Nessuno |
| 65 | `CollatzCarryBarrier.chunk015_check` | — | theorem | 535 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzCarryBarrier.chunk016` | — | def | 537 | Nessuno |
| 67 | `CollatzCarryBarrier.chunk016_check` | — | theorem | 548 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzCarryBarrier.chunk017` | — | def | 550 | Nessuno |
| 69 | `CollatzCarryBarrier.chunk017_check` | — | theorem | 561 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzCarryBarrier.chunk018` | — | def | 563 | Nessuno |
| 71 | `CollatzCarryBarrier.chunk018_check` | — | theorem | 574 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzCarryBarrier.chunk019` | — | def | 576 | Nessuno |
| 73 | `CollatzCarryBarrier.chunk019_check` | — | theorem | 587 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzCarryBarrier.chunk020` | — | def | 589 | Nessuno |
| 75 | `CollatzCarryBarrier.chunk020_check` | — | theorem | 600 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzCarryBarrier.chunk021` | — | def | 602 | Nessuno |
| 77 | `CollatzCarryBarrier.chunk021_check` | — | theorem | 613 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzCarryBarrier.chunk022` | — | def | 615 | Nessuno |
| 79 | `CollatzCarryBarrier.chunk022_check` | — | theorem | 626 | propext, Classical.choice, Quot.sound |
| 80 | `CollatzCarryBarrier.chunk023` | — | def | 628 | Nessuno |
| 81 | `CollatzCarryBarrier.chunk023_check` | — | theorem | 639 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzCarryBarrier.chunk024` | — | def | 641 | Nessuno |
| 83 | `CollatzCarryBarrier.chunk024_check` | — | theorem | 652 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzCarryBarrier.chunk025` | — | def | 654 | Nessuno |
| 85 | `CollatzCarryBarrier.chunk025_check` | — | theorem | 665 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzCarryBarrier.chunk026` | — | def | 667 | Nessuno |
| 87 | `CollatzCarryBarrier.chunk026_check` | — | theorem | 678 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzCarryBarrier.chunk027` | — | def | 680 | Nessuno |
| 89 | `CollatzCarryBarrier.chunk027_check` | — | theorem | 691 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzCarryBarrier.chunk028` | — | def | 693 | Nessuno |
| 91 | `CollatzCarryBarrier.chunk028_check` | — | theorem | 704 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzCarryBarrier.chunk029` | — | def | 706 | Nessuno |
| 93 | `CollatzCarryBarrier.chunk029_check` | — | theorem | 717 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzCarryBarrier.chunk030` | — | def | 719 | Nessuno |
| 95 | `CollatzCarryBarrier.chunk030_check` | — | theorem | 730 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzCarryBarrier.chunk031` | — | def | 732 | Nessuno |
| 97 | `CollatzCarryBarrier.chunk031_check` | — | theorem | 743 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzCarryBarrier.chunk032` | — | def | 745 | Nessuno |
| 99 | `CollatzCarryBarrier.chunk032_check` | — | theorem | 756 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzCarryBarrier.chunk033` | — | def | 758 | Nessuno |
| 101 | `CollatzCarryBarrier.chunk033_check` | — | theorem | 769 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzCarryBarrier.chunk034` | — | def | 771 | Nessuno |
| 103 | `CollatzCarryBarrier.chunk034_check` | — | theorem | 782 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzCarryBarrier.chunk035` | — | def | 784 | Nessuno |
| 105 | `CollatzCarryBarrier.chunk035_check` | — | theorem | 795 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzCarryBarrier.chunk036` | — | def | 797 | Nessuno |
| 107 | `CollatzCarryBarrier.chunk036_check` | — | theorem | 808 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzCarryBarrier.chunk037` | — | def | 810 | Nessuno |
| 109 | `CollatzCarryBarrier.chunk037_check` | — | theorem | 821 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzCarryBarrier.chunk038` | — | def | 823 | Nessuno |
| 111 | `CollatzCarryBarrier.chunk038_check` | — | theorem | 834 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzCarryBarrier.chunk039` | — | def | 836 | Nessuno |
| 113 | `CollatzCarryBarrier.chunk039_check` | — | theorem | 847 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzCarryBarrier.chunk040` | — | def | 849 | Nessuno |
| 115 | `CollatzCarryBarrier.chunk040_check` | — | theorem | 860 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzCarryBarrier.chunk041` | — | def | 862 | Nessuno |
| 117 | `CollatzCarryBarrier.chunk041_check` | — | theorem | 873 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzCarryBarrier.chunk042` | — | def | 875 | Nessuno |
| 119 | `CollatzCarryBarrier.chunk042_check` | — | theorem | 886 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzCarryBarrier.chunk043` | — | def | 888 | Nessuno |
| 121 | `CollatzCarryBarrier.chunk043_check` | — | theorem | 899 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzCarryBarrier.chunk044` | — | def | 901 | Nessuno |
| 123 | `CollatzCarryBarrier.chunk044_check` | — | theorem | 912 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzCarryBarrier.chunk045` | — | def | 914 | Nessuno |
| 125 | `CollatzCarryBarrier.chunk045_check` | — | theorem | 925 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzCarryBarrier.chunk046` | — | def | 927 | Nessuno |
| 127 | `CollatzCarryBarrier.chunk046_check` | — | theorem | 938 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzCarryBarrier.chunk047` | — | def | 940 | Nessuno |
| 129 | `CollatzCarryBarrier.chunk047_check` | — | theorem | 951 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzCarryBarrier.chunk048` | — | def | 953 | Nessuno |
| 131 | `CollatzCarryBarrier.chunk048_check` | — | theorem | 964 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzCarryBarrier.chunk049` | — | def | 966 | Nessuno |
| 133 | `CollatzCarryBarrier.chunk049_check` | — | theorem | 977 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzCarryBarrier.chunk050` | — | def | 979 | Nessuno |
| 135 | `CollatzCarryBarrier.chunk050_check` | — | theorem | 990 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzCarryBarrier.chunk051` | — | def | 992 | Nessuno |
| 137 | `CollatzCarryBarrier.chunk051_check` | — | theorem | 1003 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzCarryBarrier.chunk052` | — | def | 1005 | Nessuno |
| 139 | `CollatzCarryBarrier.chunk052_check` | — | theorem | 1016 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzCarryBarrier.chunk053` | — | def | 1018 | Nessuno |
| 141 | `CollatzCarryBarrier.chunk053_check` | — | theorem | 1029 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzCarryBarrier.chunk054` | — | def | 1031 | Nessuno |
| 143 | `CollatzCarryBarrier.chunk054_check` | — | theorem | 1042 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzCarryBarrier.chunk055` | — | def | 1044 | Nessuno |
| 145 | `CollatzCarryBarrier.chunk055_check` | — | theorem | 1055 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzCarryBarrier.chunk056` | — | def | 1057 | Nessuno |
| 147 | `CollatzCarryBarrier.chunk056_check` | — | theorem | 1068 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzCarryBarrier.chunk057` | — | def | 1070 | Nessuno |
| 149 | `CollatzCarryBarrier.chunk057_check` | — | theorem | 1081 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzCarryBarrier.chunk058` | — | def | 1083 | Nessuno |
| 151 | `CollatzCarryBarrier.chunk058_check` | — | theorem | 1094 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzCarryBarrier.chunk059` | — | def | 1096 | Nessuno |
| 153 | `CollatzCarryBarrier.chunk059_check` | — | theorem | 1107 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzCarryBarrier.chunk060` | — | def | 1109 | Nessuno |
| 155 | `CollatzCarryBarrier.chunk060_check` | — | theorem | 1120 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzCarryBarrier.chunk061` | — | def | 1122 | Nessuno |
| 157 | `CollatzCarryBarrier.chunk061_check` | — | theorem | 1133 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzCarryBarrier.chunk062` | — | def | 1135 | Nessuno |
| 159 | `CollatzCarryBarrier.chunk062_check` | — | theorem | 1146 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzCarryBarrier.chunk063` | — | def | 1148 | Nessuno |
| 161 | `CollatzCarryBarrier.chunk063_check` | — | theorem | 1159 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzCarryBarrier.chunk064` | — | def | 1161 | Nessuno |
| 163 | `CollatzCarryBarrier.chunk064_check` | — | theorem | 1172 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzCarryBarrier.chunk065` | — | def | 1174 | Nessuno |
| 165 | `CollatzCarryBarrier.chunk065_check` | — | theorem | 1185 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzCarryBarrier.chunk066` | — | def | 1187 | Nessuno |
| 167 | `CollatzCarryBarrier.chunk066_check` | — | theorem | 1198 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzCarryBarrier.chunk067` | — | def | 1200 | Nessuno |
| 169 | `CollatzCarryBarrier.chunk067_check` | — | theorem | 1211 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzCarryBarrier.chunk068` | — | def | 1213 | Nessuno |
| 171 | `CollatzCarryBarrier.chunk068_check` | — | theorem | 1224 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzCarryBarrier.chunk069` | — | def | 1226 | Nessuno |
| 173 | `CollatzCarryBarrier.chunk069_check` | — | theorem | 1237 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzCarryBarrier.chunk070` | — | def | 1239 | Nessuno |
| 175 | `CollatzCarryBarrier.chunk070_check` | — | theorem | 1250 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzCarryBarrier.chunk071` | — | def | 1252 | Nessuno |
| 177 | `CollatzCarryBarrier.chunk071_check` | — | theorem | 1263 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzCarryBarrier.chunk072` | — | def | 1265 | Nessuno |
| 179 | `CollatzCarryBarrier.chunk072_check` | — | theorem | 1276 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzCarryBarrier.chunk073` | — | def | 1278 | Nessuno |
| 181 | `CollatzCarryBarrier.chunk073_check` | — | theorem | 1289 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzCarryBarrier.chunk074` | — | def | 1291 | Nessuno |
| 183 | `CollatzCarryBarrier.chunk074_check` | — | theorem | 1302 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzCarryBarrier.chunk075` | — | def | 1304 | Nessuno |
| 185 | `CollatzCarryBarrier.chunk075_check` | — | theorem | 1315 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzCarryBarrier.chunk076` | — | def | 1317 | Nessuno |
| 187 | `CollatzCarryBarrier.chunk076_check` | — | theorem | 1328 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzCarryBarrier.chunk077` | — | def | 1330 | Nessuno |
| 189 | `CollatzCarryBarrier.chunk077_check` | — | theorem | 1341 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzCarryBarrier.chunk078` | — | def | 1343 | Nessuno |
| 191 | `CollatzCarryBarrier.chunk078_check` | — | theorem | 1354 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzCarryBarrier.chunk079` | — | def | 1356 | Nessuno |
| 193 | `CollatzCarryBarrier.chunk079_check` | — | theorem | 1367 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzCarryBarrier.chunk080` | — | def | 1369 | Nessuno |
| 195 | `CollatzCarryBarrier.chunk080_check` | — | theorem | 1380 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzCarryBarrier.chunk081` | — | def | 1382 | Nessuno |
| 197 | `CollatzCarryBarrier.chunk081_check` | — | theorem | 1393 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzCarryBarrier.chunk082` | — | def | 1395 | Nessuno |
| 199 | `CollatzCarryBarrier.chunk082_check` | — | theorem | 1406 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzCarryBarrier.chunk083` | — | def | 1408 | Nessuno |
| 201 | `CollatzCarryBarrier.chunk083_check` | — | theorem | 1419 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzCarryBarrier.chunk084` | — | def | 1421 | Nessuno |
| 203 | `CollatzCarryBarrier.chunk084_check` | — | theorem | 1432 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzCarryBarrier.chunk085` | — | def | 1434 | Nessuno |
| 205 | `CollatzCarryBarrier.chunk085_check` | — | theorem | 1445 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzCarryBarrier.chunk086` | — | def | 1447 | Nessuno |
| 207 | `CollatzCarryBarrier.chunk086_check` | — | theorem | 1458 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzCarryBarrier.chunk087` | — | def | 1460 | Nessuno |
| 209 | `CollatzCarryBarrier.chunk087_check` | — | theorem | 1471 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzCarryBarrier.chunk088` | — | def | 1473 | Nessuno |
| 211 | `CollatzCarryBarrier.chunk088_check` | — | theorem | 1484 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzCarryBarrier.chunk089` | — | def | 1486 | Nessuno |
| 213 | `CollatzCarryBarrier.chunk089_check` | — | theorem | 1497 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzCarryBarrier.chunk090` | — | def | 1499 | Nessuno |
| 215 | `CollatzCarryBarrier.chunk090_check` | — | theorem | 1510 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzCarryBarrier.chunk091` | — | def | 1512 | Nessuno |
| 217 | `CollatzCarryBarrier.chunk091_check` | — | theorem | 1523 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzCarryBarrier.chunk092` | — | def | 1525 | Nessuno |
| 219 | `CollatzCarryBarrier.chunk092_check` | — | theorem | 1536 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzCarryBarrier.chunk093` | — | def | 1538 | Nessuno |
| 221 | `CollatzCarryBarrier.chunk093_check` | — | theorem | 1549 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzCarryBarrier.chunk094` | — | def | 1551 | Nessuno |
| 223 | `CollatzCarryBarrier.chunk094_check` | — | theorem | 1562 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzCarryBarrier.chunk095` | — | def | 1564 | Nessuno |
| 225 | `CollatzCarryBarrier.chunk095_check` | — | theorem | 1575 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzCarryBarrier.chunk096` | — | def | 1577 | Nessuno |
| 227 | `CollatzCarryBarrier.chunk096_check` | — | theorem | 1588 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzCarryBarrier.chunk097` | — | def | 1590 | Nessuno |
| 229 | `CollatzCarryBarrier.chunk097_check` | — | theorem | 1601 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzCarryBarrier.chunk098` | — | def | 1603 | Nessuno |
| 231 | `CollatzCarryBarrier.chunk098_check` | — | theorem | 1614 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzCarryBarrier.chunk099` | — | def | 1616 | Nessuno |
| 233 | `CollatzCarryBarrier.chunk099_check` | — | theorem | 1627 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzCarryBarrier.chunk100` | — | def | 1629 | Nessuno |
| 235 | `CollatzCarryBarrier.chunk100_check` | — | theorem | 1640 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzCarryBarrier.chunk101` | — | def | 1642 | Nessuno |
| 237 | `CollatzCarryBarrier.chunk101_check` | — | theorem | 1653 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzCarryBarrier.chunk102` | — | def | 1655 | Nessuno |
| 239 | `CollatzCarryBarrier.chunk102_check` | — | theorem | 1666 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzCarryBarrier.chunk103` | — | def | 1668 | Nessuno |
| 241 | `CollatzCarryBarrier.chunk103_check` | — | theorem | 1679 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzCarryBarrier.chunk104` | — | def | 1681 | Nessuno |
| 243 | `CollatzCarryBarrier.chunk104_check` | — | theorem | 1692 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzCarryBarrier.chunk105` | — | def | 1694 | Nessuno |
| 245 | `CollatzCarryBarrier.chunk105_check` | — | theorem | 1705 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzCarryBarrier.chunk106` | — | def | 1707 | Nessuno |
| 247 | `CollatzCarryBarrier.chunk106_check` | — | theorem | 1718 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzCarryBarrier.chunk107` | — | def | 1720 | Nessuno |
| 249 | `CollatzCarryBarrier.chunk107_check` | — | theorem | 1731 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzCarryBarrier.chunk108` | — | def | 1733 | Nessuno |
| 251 | `CollatzCarryBarrier.chunk108_check` | — | theorem | 1744 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzCarryBarrier.chunk109` | — | def | 1746 | Nessuno |
| 253 | `CollatzCarryBarrier.chunk109_check` | — | theorem | 1757 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzCarryBarrier.chunk110` | — | def | 1759 | Nessuno |
| 255 | `CollatzCarryBarrier.chunk110_check` | — | theorem | 1770 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzCarryBarrier.chunk111` | — | def | 1772 | Nessuno |
| 257 | `CollatzCarryBarrier.chunk111_check` | — | theorem | 1783 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzCarryBarrier.chunk112` | — | def | 1785 | Nessuno |
| 259 | `CollatzCarryBarrier.chunk112_check` | — | theorem | 1796 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzCarryBarrier.chunk113` | — | def | 1798 | Nessuno |
| 261 | `CollatzCarryBarrier.chunk113_check` | — | theorem | 1809 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzCarryBarrier.chunk114` | — | def | 1811 | Nessuno |
| 263 | `CollatzCarryBarrier.chunk114_check` | — | theorem | 1822 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzCarryBarrier.chunk115` | — | def | 1824 | Nessuno |
| 265 | `CollatzCarryBarrier.chunk115_check` | — | theorem | 1835 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzCarryBarrier.chunk116` | — | def | 1837 | Nessuno |
| 267 | `CollatzCarryBarrier.chunk116_check` | — | theorem | 1848 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzCarryBarrier.chunk117` | — | def | 1850 | Nessuno |
| 269 | `CollatzCarryBarrier.chunk117_check` | — | theorem | 1861 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzCarryBarrier.chunk118` | — | def | 1863 | Nessuno |
| 271 | `CollatzCarryBarrier.chunk118_check` | — | theorem | 1874 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzCarryBarrier.chunk119` | — | def | 1876 | Nessuno |
| 273 | `CollatzCarryBarrier.chunk119_check` | — | theorem | 1887 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzCarryBarrier.chunk120` | — | def | 1889 | Nessuno |
| 275 | `CollatzCarryBarrier.chunk120_check` | — | theorem | 1900 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzCarryBarrier.chunk121` | — | def | 1902 | Nessuno |
| 277 | `CollatzCarryBarrier.chunk121_check` | — | theorem | 1913 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzCarryBarrier.chunk122` | — | def | 1915 | Nessuno |
| 279 | `CollatzCarryBarrier.chunk122_check` | — | theorem | 1926 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzCarryBarrier.chunk123` | — | def | 1928 | Nessuno |
| 281 | `CollatzCarryBarrier.chunk123_check` | — | theorem | 1939 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzCarryBarrier.chunk124` | — | def | 1941 | Nessuno |
| 283 | `CollatzCarryBarrier.chunk124_check` | — | theorem | 1952 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzCarryBarrier.chunk125` | — | def | 1954 | Nessuno |
| 285 | `CollatzCarryBarrier.chunk125_check` | — | theorem | 1964 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzCarryBarrier.chunk126` | — | def | 1966 | Nessuno |
| 287 | `CollatzCarryBarrier.chunk126_check` | — | theorem | 1976 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzCarryBarrier.allChunks` | — | def | 1978 | Nessuno |
| 289 | `CollatzCarryBarrier.all_chunks_valid` | — | theorem | 2109 | propext, Classical.choice, Quot.sound |
| 290 | `CollatzCarryBarrier.totalLength_allChunks` | — | theorem | 2239 | Nessuno |
| 291 | `CollatzCarryBarrier.finite_barrier_contraction_below_16384` | — | theorem | 2244 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzCarryBarrier.test_19` | — | theorem | 2253 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzCarryBarrier.test_27` | — | theorem | 2259 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzCarryBarrier.test_850` | — | theorem | 2265 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzCarryBarrier.warning_19_k8` | — | theorem | 2271 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzCarryBarrier.warning_35_k3` | — | theorem | 2277 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzCarryBarrier.warning_850_k3` | — | theorem | 2283 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzCarryBarrier.transitionCount` | — | def | 2293 | Nessuno |
| 299 | `CollatzCarryBarrier.oneRunsFrom` | — | def | 2298 | Nessuno |
| 300 | `CollatzCarryBarrier.maximalOneRuns` | — | def | 2303 | propext, Quot.sound |
| 301 | `CollatzCarryBarrier.popCount_zero` | @[simp] | theorem | 2305 | propext, Quot.sound |
| 302 | `CollatzCarryBarrier.popCount_bit` | @[simp] | theorem | 2307 | propext, Quot.sound |
| 303 | `CollatzCarryBarrier.xor_shiftRight_one_bit` | — | theorem | 2316 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzCarryBarrier.bitIslands_zero` | @[simp] | theorem | 2323 | propext, Quot.sound |
| 305 | `CollatzCarryBarrier.bitIslands_eq_transitionCount` | — | theorem | 2326 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzCarryBarrier.oneRunsFrom_false` | — | theorem | 2339 | propext |
| 307 | `CollatzCarryBarrier.transitionCount_eq_two_sided_runs` | — | theorem | 2347 | propext, Quot.sound |
| 308 | `CollatzCarryBarrier.transitionCount_add_low_bit` | — | theorem | 2357 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzCarryBarrier.bitIslands_even` | — | theorem | 2364 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzCarryBarrier.bitIslands_odd` | — | theorem | 2370 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzCarryBarrier.bitIslands_add_mod_two` | — | theorem | 2376 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzCarryBarrier.weighted_island_potential_correction` | — | theorem | 2383 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzCarryBarrier.testBit_xor_shiftRight_one` | — | theorem | 2395 | propext, Quot.sound |
| 314 | `CollatzCarryBarrier.bitIslands_bit` | — | theorem | 2400 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzCarryBarrier.popCount_two_mul` | @[simp] | theorem | 2405 | propext, Quot.sound |
| 316 | `CollatzCarryBarrier.popCount_two_mul_add_one` | @[simp] | theorem | 2409 | propext, Quot.sound |
| 317 | `CollatzCarryBarrier.bitIslands_two_mul` | — | theorem | 2413 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzCarryBarrier.bitIslands_two_mul_add_one` | — | theorem | 2417 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzCarryBarrier.maximalOneRuns_two_mul` | — | theorem | 2422 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzCarryBarrier.maximalOneRuns_two_mul_add_one` | — | theorem | 2431 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzCarryBarrier.maximalOneRuns_pos` | — | theorem | 2438 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzCarryBarrier.bitIslands_pos` | — | theorem | 2452 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzCarryBarrier.maximalOneRuns_eq_zero_iff` | — | theorem | 2457 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzCarryBarrier.bitIslands_eq_zero_iff` | — | theorem | 2466 | propext, Classical.choice, Quot.sound |
| 325 | `CollatzCarryBarrier.oneRunsFrom_le_count` | — | theorem | 2475 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzCarryBarrier.maximalOneRuns_le_popCount` | — | theorem | 2483 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzCarryBarrier.bitIslands_le_two_popCount` | — | theorem | 2487 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzCarryBarrier.transitionCount_le_length` | — | theorem | 2493 | propext, Quot.sound |
| 329 | `CollatzCarryBarrier.bitIslands_le_size` | — | theorem | 2501 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzCarryBarrier.standardStep` | — | def | 2506 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzCarryBarrier.standardOrbit` | — | def | 2510 | propext, Classical.choice, Quot.sound |
| 332 | `CollatzCarryBarrier.AcceleratedConverges` | — | def | 2514 | propext, Classical.choice, Quot.sound |
| 333 | `CollatzCarryBarrier.StandardConverges` | — | def | 2519 | propext, Classical.choice, Quot.sound |
| 334 | `CollatzCarryBarrier.StandardReaches` | — | def | 2523 | propext, Classical.choice, Quot.sound |
| 335 | `CollatzCarryBarrier.AcceleratedCollatzConjecture` | — | def | 2527 | propext, Classical.choice, Quot.sound |
| 336 | `CollatzCarryBarrier.StandardCollatzConjecture` | — | def | 2531 | propext, Classical.choice, Quot.sound |
| 337 | `CollatzCarryBarrier.UniformNegativeDrift` | — | def | 2536 | propext, Classical.choice, Quot.sound |
| 338 | `CollatzCarryBarrier.acceleratedOrbit_zero` | — | lemma | 2541 | propext, Classical.choice, Quot.sound |
| 339 | `CollatzCarryBarrier.acceleratedOrbit_succ` | — | lemma | 2544 | propext, Classical.choice, Quot.sound |
| 340 | `CollatzCarryBarrier.acceleratedOrbit_add` | — | lemma | 2548 | propext, Classical.choice, Quot.sound |
| 341 | `CollatzCarryBarrier.standardOrbit_zero` | — | lemma | 2554 | propext, Classical.choice, Quot.sound |
| 342 | `CollatzCarryBarrier.standardOrbit_add` | — | lemma | 2557 | propext, Classical.choice, Quot.sound |
| 343 | `CollatzCarryBarrier.acceleratedStep_pos` | — | lemma | 2562 | propext, Classical.choice, Quot.sound |
| 344 | `CollatzCarryBarrier.acceleratedOrbit_pos` | — | lemma | 2571 | propext, Classical.choice, Quot.sound |
| 345 | `CollatzCarryBarrier.standardReaches_refl` | — | lemma | 2579 | propext, Classical.choice, Quot.sound |
| 346 | `CollatzCarryBarrier.standardReaches_trans` | — | lemma | 2582 | propext, Classical.choice, Quot.sound |
| 347 | `CollatzCarryBarrier.standardReaches_acceleratedStep` | — | lemma | 2591 | propext, Classical.choice, Quot.sound |
| 348 | `CollatzCarryBarrier.standardReaches_acceleratedOrbit` | — | lemma | 2604 | propext, Classical.choice, Quot.sound |
| 349 | `CollatzCarryBarrier.standardConverges_of_acceleratedConverges` | — | theorem | 2614 | propext, Classical.choice, Quot.sound |
| 350 | `CollatzCarryBarrier.acceleratedCollatzConjecture_of_uniformNegativeDrift` | — | theorem | 2623 | propext, Classical.choice, Quot.sound |
| 351 | `CollatzCarryBarrier.collatzConjectures_of_uniformNegativeDrift` | — | theorem | 2649 | propext, Classical.choice, Quot.sound |
| 352 | `CollatzCarryBarrier.collatzConjectures_of_barrierPotentialDrift` | — | theorem | 2661 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
