# Lettura `self` della copia pulita — Livello 6

## Esito

**PASS: nessun gap trovato nella copia pulita `checks/11-proof.md`.** Questa è una lettura dell'autore/integratione,
non una revisione indipendente.

## Enunciato e quantificatori

- `cycle_logRatio_error_int` richiede `0<k`, `0<n`, `0≤C` e l'equazione intera; il valore assoluto è scaricato dalla
  positività dimostrata, non da un'ipotesi nascosta.
- `cycle_exists_convs_int` usa la soglia stretta generale; `cycle_exists_convs_of_power_threshold` usa la variante non
  stretta, ma conserva `hpos`, `herror`, `hcycle` e `hpower`. Il `C : ℤ` pubblico non viene cambiato: la prova ricava
  `C>0` prima del `lift` a `ℕ`.
- `cycle_exists_convs_of_correction_le` conserva esplicitamente `C≤3^S`; nessun teorema deriva quel dato dalla
  minimalità o dal bound sharp.
- Le ridotte sono agli indici `0,…,10`, con periodo/odd count nell'ordine `S/k`. `q.den≤k` è usato al posto di una
  non necessaria coprimalità.
- L'esclusione dei piccoli periodi richiede `0<n`, `0<k`, `k≤12` e un ritorno effettivo; il periodo non è richiesto
  minimale e il risultato non si estende a `k≥13`.
- Il bilancio `Nat.size` richiede `0<n`; zero è trattato come controesempio. `AllOddOverflow` e `NoOddOverflow`
  quantificano sui soli passi dispari del prefisso.
- L'uguaglianza di correzione è `OddSuffix` su tutta la parola finita; il testimone `12→6→3→5→8` non è chiamato ciclo.
- Level 8 è `∀n,1≤n→∃m,orbit n m=1` soltanto sotto `h6` e `h7`. Zero resta escluso.

## Copertura dei casi

1. **Segno delle potenze:** disuguaglianza larga da `C≥0`, uguaglianza esclusa per parità con `k>0`.
2. **Denominatore razionale:** ridotto o no, tramite `q.den∣k`; non serve il caso coprimo.
3. **Soglie:** stretta per il wrapper generale; non stretta per il confronto power-only perché `herror` è stretto.
4. **Ridotte residue:** `0/1`, `1/2`, `41/65` non passano Legendre e sono coperte dalla valutazione diretta, non
   dichiarate inesistenti.
5. **Piccoli periodi:** bound analitico `n≤150`, poi tutti i 1.776 casi `n≥3`; i punti `1` e `2` hanno testimoni
   separati.
6. **Passi binari:** pari, dispari-overflow e dispari-nonoverflow; il confine di uguaglianza appartiene all'overflow.
7. **Correzione:** passo pari con `C=0` oppure `C>0`; quest'ultimo rende stretto il bound dopo un bit pari.
8. **Cicli Level 7:** small-height, large-height convergente, large-height non-convergente; nessun caso viene
   identificato con small-period.
9. **Discesa:** rami `NoOddOverflowOrbit` e negazione, entrambi alimentati dalla rigidità del Livello 6.
10. **Chiusura:** discesa → boundedness → ripetizione → periodo positivo → valore `1` o `2` → arrivo a `1`.

## Risultati esterni

L'unico risultato non banale direttamente applicato da Mathlib per la riduzione CF è
`Real.exists_convs_eq_rat`, con l'ipotesi esatta al denominatore `q.den`. Per la letteratura classica,
`work/LiteratureApiAudit.md` riporta `Δ<m/x_min` con `m` minimi locali e non usa il risultato come prova Lean globale.
La fedeltà è rispetto a `problem.md` e agli enunciati effettivamente compilati; questo non è un progetto di
riproduzione integrale delle fonti bibliografiche.

## Conclusione

La copia pulita non rimuove premesse, non scambia `m`, periodo, odd count e minimi locali, non nasconde i residui e non
presenta la chiusura condizionata come soluzione di Collatz.
