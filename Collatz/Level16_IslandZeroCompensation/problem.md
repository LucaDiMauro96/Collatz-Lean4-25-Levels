# Level 16 — obiettivo letterale Island/Zero Compensation

Creare `Collatz/Level16_IslandZeroCompensation/CollatzIslandCompensation.lean`, autonomo con solo `import Mathlib`, senza modificare i Livelli 1–15, senza `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, assiomi custom o kernel-skip; soltanto `propext`, `Classical.choice`, `Quot.sound`.

Obiettivo congiunto richiesto:

1. Per `n≥1`, `bitIslands n≤2*Nat.popCount n` e `bitIslands n≤2*zeroBits n+2`; da `zeroBits n≥bitIslands n+1`, esistenza di `p<Nat.size n` con `(n/2^p)%4=0`.
2. Decomposizione in `Int` della variazione di `barrierPotential` nei blocchi; affermazione che ogni aumento `bitIslands +2` crei almeno `+1 zeroBits`; per tutti i 16 GrowthWitness del Livello 15, discesa di `regPotential 3` o accorciamento del prefisso sopra la prima barriera `00`.
3. Principio generale di Lyapunov per ogni `Φ:ℕ→ℕ` con drop globale limitato esplicito; per `w≥3`, calo di `regPotential w` in ogni passo pari di almeno `w-1≥2`.
4. Determinazione e certificazione kernel della minima costante intera `c_reg` per la discesa di `regPotential 3` per ogni `3≤n<65536` entro `c_reg*Nat.size n`, con chunk bilanciati e senza `native_decide`, confrontandola con `c=13`.

La regola di onestà richiede `[P]` per ogni identità e certificato. Se una clausola è falsa, va refutata formalmente e sostituita soltanto da enunciati esplicitamente distinti. Il caso A non viene preferito al caso B: si cerca un invariante reale o una refutazione precisa dell'erosione.
