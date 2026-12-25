# Ricomputazione indipendente — Livello 7

## Comando ed esito

```bash
python3 Collatz/Level7_PenultimateBridge/work/independent_checks.py
```

Exit status `0`; log `checks/independent-checks.log`. Python 3.12.14, sola standard library, definizioni reimplementate
senza leggere il codice Lean.

```text
PASS TOTAL: 15299 assertions; all scheduled checks completed
```

## Copertura

| Area | Controlli | Esito |
|---|---:|---|
| Dati affini | 129 coppie con gap positivo, `S=0` incluso | Cutoff ottimale 572 a `(16,10)`; successivo intero respinto |
| Orbita effettiva | 10.830 casi non banali, 10.868 positivi | Solo 18 ritorni a `1,2`, tempi pari |
| Separazione affine/orbita | `(3,5,3,15)` | Dati validi, orbita `1`, `S=2`, `C=5` |
| Bit balance | 2.176 prefissi | 1.015 cancellazioni sparse, 838 compensazioni senza drop |
| Bound normalizzato | 109 esempi razionali esatti | Entrambe le maggiorazioni retaining-`n` e height-free |
| Famiglia astratta | Tutti `3≤t≤100` | Equazione, correzione, crescita e coda Baker esponente uno |
| Carry edge | Tutti `3≤n≤1000` | Tempi di arrivo e drop di valore/taglia; `n=2`, `n=1`, zero |
| Denominatore 19 | Potenze intere | `2^19<3^12`, denominatore ridotto 19 |

Le identità e disuguaglianze aritmetiche usano interi/`Fraction` esatti. `Decimal` a 80 cifre è usato soltanto per il
sanity check `log(4/3)>1/5`; non sostituisce la prova generale Lean.

Il primo run aveva contato 110 coppie perché escludeva `S=0`; è stato corretto prima di registrare PASS, in accordo con
il dominio effettivo del componente affine. Non è stato modificato alcun enunciato Lean per adeguarlo al test.
