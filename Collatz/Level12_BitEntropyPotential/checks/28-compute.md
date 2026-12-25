# Riparazione strutturale — ricalcolo indipendente

PASS. `work/independent_checks.py` e i quattro test fail-closed del generatore sono stati rieseguiti con successo. Il ricalcolo copre la finestra e il ciclo di 27, 16381 profili, Hamming/zeroBits, run pari e trailing-one, il ponte ordinario/accelerato e i controesempi di potenziale.

L'equivalenza zero-bit/size è puramente algebrica e non richiede nuovi dati numerici: `zeroBits n + Nat.popCount n = Nat.size n`. La sua verifica Lean non usa assiomi oltre quelli standard.
