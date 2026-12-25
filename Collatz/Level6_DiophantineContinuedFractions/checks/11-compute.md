# Ricomputazione indipendente — Livello 6

## Comando ed esito

Dalla radice del repository:

```bash
python3 Collatz/Level6_DiophantineContinuedFractions/work/independent_checks.py
```

Exit status `0`. Il programma è project-owned, usa soltanto la standard library di Python 3.12.14 e reimplementa le
definizioni senza leggere il codice Lean. Log completo: `checks/independent-checks.log`.

Risultato finale:

```text
PASS TOTAL: 59879 assertions; all scheduled checks completed
```

## Copertura

| Area | Ricomputazione | Esito |
|---|---:|---|
| Piccoli periodi | 1.776 casi con `3≤n≤150`, `1≤k≤12`; 1.800 casi positivi totali | Solo 12 ritorni, tutti a `n=1,2` e tempi pari |
| Rapporto sharp | 43 coppie di esponenti ammissibili | Massimo `1944/13` a `(k,S)=(8,5)`, minore di `150` |
| Bit balance | 2.176 prefissi `1≤n≤128`, `0≤k≤16`; 17.408 singoli passi | Identità, bound, entrambi i casi di uguaglianza verificati |
| Parity words | Tutte le 8.191 parole di lunghezza `0,…,12` | 91 uguaglianze `OddSuffix`, 8.100 disuguaglianze strette |
| Suffix identities | 169 coppie `0≤d,r≤12` | `S=r` e `C+2^(d+r)=3^r2^d` |
| Frazioni continue | Ricorrenza esatta e sviluppo decimale a 180 cifre | Prefisso e undici ridotte coincidenti |
| Power brackets | Interi arbitrariamente grandi | `3^15601<2^24727`, `2^50508<3^31867` |
| Power/Legendre | Decimal a 90 e 160 cifre | Tre successi e tre insuccessi, stabili fra le precisioni |
| Contromodelli | `(2,4,2,14)`, `(1,8,4,175)`, `(12,5,3,60)` | Inferenze numerator-one/minimalità respinte |

Tutte le identità aritmetiche e le disuguaglianze fra potenze usano interi esatti. `decimal` è limitato alle quantità
logaritmiche; per le sei condizioni power-only il segno del confronto è stato richiesto uguale a due precisioni. Le
ricomputazioni numeriche non sostituiscono le prove generali Lean e non vengono estese oltre gli intervalli dichiarati.

Sono inoltre verificati gli anchor manuali: zero invalida il block bound, `n=1` è il confine overflow, `n=9` è
non-overflow per due passi, e il prefisso `12→6→3→5→8` ha `C=20>9` senza chiudersi.
