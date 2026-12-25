# Collatz — Livello 1 in ZFC

Formalizzare in Lean 4/Mathlib, senza `sorry`, `admit`, assiomi custom o `native_decide`, il Livello 1 richiesto nel brief allegato (`problem.txt`): dinamica classica e accelerata, vettore di parità, shift, prefissi modulo `2^k`, identità/maggiorazioni di traiettoria, discesa condizionata da Cesàro, frequenza del ciclo banale, misura Bernoulli e risultato quasi ovunque, interfaccia condizionale per la rigidità diofantea. Ogni teorema pubblico deve avere soltanto gli assiomi standard `propext`, `Classical.choice`, `Quot.sound` quando questi sono necessari.

Vincolo di fedeltà: se un enunciato del brief è falso o insufficiente, non dimostrare un enunciato diverso spacciandolo per quello; registrarlo e dimostrare la versione matematicamente corretta, separando ipotesi aperte e risultati incondizionati. Non affermare la congettura di Collatz.

**Errata corrige del coordinatore:** la precedente avvertenza che `1/2 < log 2/log 3` fosse falsa era un mio errore. La disuguaglianza è **vera** (`log 3 < log 4 = 2 log 2`), formalmente verificata nel contributo m6. Usare la soglia originale.

Output previsto: modulo autonomo in `Collatz/Standalone/CollatzDeltaErgodic.lean`, documentazione, tabella di verifica e nota Gauss–Eulero (massimo 15 righe), compilazione e `#print axioms` effettivi.
