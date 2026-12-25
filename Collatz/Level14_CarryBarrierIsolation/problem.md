# Level 14 — Carry Barrier Isolation

Creare `Collatz/Level14_CarryBarrierIsolation/CollatzCarryBarrier.lean`, autonomo con solo `import Mathlib`, senza modificare i Livelli 1–13, senza `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, assiomi custom o meccanismi che saltino il kernel; soltanto `propext`, `Classical.choice`, `Quot.sound`.

Obiettivi richiesti:

1. Per `p≥1`, `hi=n/2^p`, `lo=n%2^p`, dimostrare la formula posizionale per `3n+1`, con `carry_p=(3lo+1)/2^p`, e `carry_p∈{0,1,2}`.
2. Dimostrare `double_zero_blocks_carry_cascade`: per `n` dispari e `(n/2^p)%4=0`, il quoziente `(3hi+carry_p)/4` è `3*(hi/4)` e tutti i bit di indice `j≥p+2` di `3n+1` dipendono soltanto da `hi/4`, non da `lo`. Delimitare onestamente la portata della barriera per un passo affine e per l'orbita accelerata.
3. Definire localmente `Nat.popCount n := n.bits.count true` e `bitIslands n := Nat.popCount (n ^^^ (n >>> 1))`; dimostrare `bitIslands n=0 ↔ n=0`, chiarire la relazione esatta fra transizioni XOR e massimali run di uno e collegare le barriere all'evoluzione locale.
4. Certificare nel kernel ordinario, con chunk bilanciati da 128–256 elementi e senza `native_decide`, che per ogni `3≤n<16384` esiste `1≤k≤15*Nat.size n` tale che un potenziale arricchito basato su `(Nat.size n, Nat.popCount n, bitIslands n)` decresca strettamente lungo `acceleratedOrbit`.
5. Dimostrare soltanto in forma condizionale che il drift negativo uniforme del potenziale per ogni `n≥3` implica `AcceleratedCollatzConjecture ∧ StandardCollatzConjecture`, per induzione ben fondata. Non abitare il drift e non asserire Collatz incondizionatamente.

I casi `19`, `27`, `850` devono comparire come test espliciti del potenziale, dopo aver controllato tutti i tempi candidati. Uno scan Python/CSV è soltanto un audit indipendente, non un certificato Lean. Non iniziare i Livelli 15 o 16.

Output: `VERIFICATION.md` con tutti i rapporti reali `#print axioms`, attributi e apostrofi; `README.md` sui 14 livelli e sul teorema `00`; `proof.md`; `checks/SHA256SUMS`; chiusura Siege soltanto se tutti gli obiettivi sono effettivamente dimostrati; build diretta, `lake build Collatz` e build completa senza errori né warning.
