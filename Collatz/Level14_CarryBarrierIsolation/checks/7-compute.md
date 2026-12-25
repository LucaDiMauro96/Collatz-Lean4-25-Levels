# CHECK #7 — audit numerico indipendente

PASS (solo per l'enunciato numerico finito, non per il certificato Lean).

Il programma `work/independent_checks.py`, scritto dal coordinatore, usa interi Python a precisione arbitraria e definizioni separate da quelle del membro D. Confronta il suo risultato con lo scan indipendente `smy01hjv4/m3`:

- 16381/16381 input hanno un calo di `size+popCount+bitIslands` entro `15*size`;
- massimo primo tempo 105 a 13449 in entrambe le implementazioni;
- anchor 19: tempo 4, valore 11, potenziale 11→10;
- anchor 27: tempo 3, valore 31, potenziale 12→11;
- anchor 850: tempo 1, valore 425, potenziale 23→21;
- fallimenti isolati: 12 potenze di due per `popCount`, 13 numeri di Mersenne per `bitIslands`.

L'audit verifica anche 262144 equivalenze XOR-zero, 262143 identità XOR/run, 114688 tagli posizionali dispari, 36864 quozienti con doppio zero e 220281 bit alti.

Output grezzo: `checks/independent-checks.log`. Dati: `work/potential_comparison.json`, `work/all_starts.csv`, `work/mandatory_trajectories.csv`.

Limite: nessuna riga Python o CSV è una prova kernel; il goal resta aperto fino al certificato Lean chunkato e alla verifica di tutti gli altri componenti.
