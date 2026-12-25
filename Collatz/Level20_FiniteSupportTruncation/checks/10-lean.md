# Verifica Lean del risultato finale #10

La release canonica `CollatzFiniteSupportTruncation.lean` supera:

1. build diretta: exit 0, zero errori/warning, 23,77 s;
2. `lake build Collatz`: 8727 job, exit 0, zero errori/warning, 27,41 s;
3. 286 rapporti `#print axioms` sull'esatto sorgente: soltanto `propext`, `Classical.choice`, `Quot.sound`;
4. 25 `#check` sul modulo importato, inclusi supporto, quasi-ribelle, equivalenza lista/finset, intersezioni rappresentative, decomposizione e minimale;
5. audit statico: tutte le 78 intersezioni e i 30 zeri corrispondono alle tabelle, senza costrutti vietati.

Il metodo `List.range'`/`countP` e il teorema `shellRebel_inter_card_eq_natCount` evitano la valutazione monolitica di `Fin 4096`. Tutte le prove usano il kernel ordinario, senza `native_decide`.
