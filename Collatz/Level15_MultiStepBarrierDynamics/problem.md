# Level 15 — obiettivo letterale Multi-Step Barrier Dynamics

Creare `Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean`, autonomo con solo `import Mathlib`, senza modificare i Livelli 1–14 e senza `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, assiomi custom o kernel-skip; soltanto `propext`, `Classical.choice`, `Quot.sound`.

L'obiettivo richiesto comprende congiuntamente:

1. Per ogni `n≥2` pari, `bitIslands (n/2)=bitIslands n` e `barrierPotential (n/2)+1=barrierPotential n`; telescopia `barrierPotential (n/2^e)+e=barrierPotential n` se `2^e∣n` e `n≥2^e`.
2. Per `n=2^r*m-1`, `r≥1`, `Odd m`, la formula `bitIslands n=bitIslands (m-1)+2` (e `bitIslands (2^r-1)=2` per `m=1`); dopo `r` passi dispari ed `e≥1` pari con `2^e∣3^r*m-1`, orbita `(3^r*m-1)/2^e` e `P(orbita)+e=P(3^r*m-1)`; classificazione kernel completa per `1≤r,e≤4`.
3. `hasDoubleZeroAt n p := (n/2^p)%4=0`; traslazione delle barriere nei passi pari e creazione delle barriere ai tagli 0 e 1 se `n%8=0`.
4. Per ogni `3≤n<65536`, esistenza di `1≤k≤12*Nat.size n` con `P(acceleratedOrbit n k)<P n`, certificata con chunk bilanciati e senza `native_decide`.
5. Se una costante `c≥1` rende globale il calo limitato di `P`, implicazione diretta alla `BitPotentialDriftHypothesis` del Livello 12 e a entrambe le congetture di Collatz, con ogni premessa globale esplicita.

La regola di onestà richiede `[P]` incondizionato per ogni identità e certificazione. Se una clausola è falsa, occorre refutarla formalmente e separare le formule corrette: nessuna sostituzione silenziosa del goal.
