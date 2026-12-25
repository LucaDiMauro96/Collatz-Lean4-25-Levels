# Verifica Lean del risultato finale #12

La release canonica `CollatzWeightedTransfer.lean` supera:

1. build diretta: exit 0, zero errori/warning;
2. `lake build Collatz`: 8726 job, exit 0, zero errori/warning;
3. 321 rapporti `#print axioms` sull'esatto sorgente: soltanto `propext`, `Classical.choice`, `Quot.sound`, con 3 dichiarazioni prive di assiomi;
4. 41 `#check` sul modulo importato, inclusi generatrice, massa, Chernoff, decadimento, collasso generale, quattro autovalori, proiezioni, contrazione stretta supplementare e ponte affine;
5. audit statico: nessun costrutto vietato nel codice e nessun rapporto mancante.

Le clausole false non sono state nascoste: `normalizedTransfer_K_ones` fissa il vettore uno al tempo K, quindi la proiezione non contrae strettamente tutto lo spazio. La contrazione globale dimostrata appartiene invece a `contractiveTransfer`, con il fattore supplementare 1/(1+λ). Il ponte rilasciato è l'equivalenza affine corretta; la misura globale dei sopravvissuti non viene dedotta.
