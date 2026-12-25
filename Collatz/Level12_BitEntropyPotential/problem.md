# Level 12 — Bit Entropy Potential

Creare `Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean`, autonomo con solo `import Mathlib`, senza modificare i Livelli 1–11, senza `sorry`, `admit`, `native_decide`, `opaque`, `unsafe` o assiomi custom; soltanto `propext`, `Classical.choice`, `Quot.sound`.

Obiettivi richiesti: definizioni accelerate e peso di Hamming; invarianza nei passi pari; collasso dei run finali di bit 1 con `n+1=2^r*m`, `Odd m`, `r≥1`; `zeroBits`; passi pari iniziali e bilancio a blocchi; certificato richiesto `c=12` per `3≤n<16384`; `bitPotential α β n=α*Nat.size n+β*Nat.popCount n`; equivalenze condizionate fra `LinearBitWindowCollatzConjecture` e `BitPotentialDriftHypothesis`, con chiusura condizionata a Carry, convergenza accelerata e standard.

Correzione trovata durante il lavoro: `n=27` non ammette alcun `k` con `2*cycleOdds 27 k<k`. Quindi sia il certificato `c=12` sia l'intera `LinearBitWindowCollatzConjecture`, così come definita, sono falsi. La refutazione deve essere formalizzata; nessuna delle proposizioni false va abitata o aggirata cambiandone silenziosamente il significato.
