# Ricomputazione indipendente — Livello 8

## Comando ed esito

```bash
python3 Collatz/Level8_CompleteCollatzConjecture/work/independent_checks.py
```

Exit status `0`; log `checks/independent-checks.log`. Python 3.12.14, sola standard library e interi esatti.

```text
PASS TOTAL: 59687 assertions; all scheduled checks completed
```

## Copertura

| Area | Controlli | Esito |
|---|---:|---|
| Clock standard/accelerato | 25.600 stati `1≤n≤256`, `0≤m<100` | Identità e bound `m≤clock≤2m` |
| Stati di arrivo | 8.995 stati accelerati a `1`; confronto `1≤n≤1000` | Arrivi nelle due mappe coerenti |
| Coerenza diagonale 2-adica | 5.824 leggi `n<64`, `0≤k≤l≤12` | `(n mod 2^l) mod 2^k = n mod 2^k` |
| Cassetto | 65 orbite `0≤n<65` | Collisioni ordinate, `i+p≤2^L` |
| Periodi finiti | 10.830 casi non banali | Solo 18 ritorni a `1,2`, tempi pari |
| `S=1` | Stesso rettangolo | Esattamente `(1,2)` e `(2,2)` |
| Sharp scaled | Due esempi large-k | `(n+1)(A-B)≤B(Q-1)` |
| Discesa condizionata | `3≤n≤100` | Tempi positivi con valore minore |

Il clock viene calcolato accumulando costo uno sui passi pari e due sui dispari; non si usa un'espressione globale
approssimata dei tempi. Zero è verificato come punto fisso. Gli anchor `3` e `1` distinguono il ciclo standard di
lunghezza tre da quello accelerato di lunghezza due.

Il primo output ha stampato per errore 32.768 nel titolo della coerenza; è stato corretto in 5.824, valore effettivo
`64·13·14/2`, e il programma è stato rieseguito. Il totale delle assertion era già calcolato sui test corretti.
