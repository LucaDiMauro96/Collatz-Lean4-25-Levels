# Verifica Lean del risultato finale #8

Il modulo installato `CollatzTransferOperator.lean` è la copia esatta del candidato compilato. Sono passati:

1. build diretta con `warningAsError true`: exit 0, zero errori/warning;
2. `lake build Collatz`: 8725 job, exit 0, zero errori/warning;
3. 212 rapporti `#print axioms` sull'esatto sorgente, inclusi i membri privati: soltanto `propext`, `Classical.choice`, `Quot.sound`, con 2 dichiarazioni prive di assiomi;
4. 31 `#check` sul modulo importato, inclusi `truncTransfer_one_ne_id`, `truncMatrix_pow_four/six`, le due non-uniformità al tempo precedente, massa, momento e supporto;
5. audit statico `verify_release.py`: nessun costrutto vietato e nessun rapporto mancante.

Le dichiarazioni Lean refutano l'identità (`truncTransfer_one_ne_id`) e dimostrano il mixing finito. Quindi l'obiettivo letterale che richiedeva identità e refutazione del mixing è insoddisfacibile; la release contiene la formulazione corretta, non una prova della premessa falsa.
