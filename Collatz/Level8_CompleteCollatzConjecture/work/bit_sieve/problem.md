# BitRunSieve — Gradini 8A, 8B, 8C

Creare `CollatzBitRunSieve.lean` autonomo con il solo `import Mathlib`, senza modificare `CollatzMasterArchitecture.lean` o i Livelli 1–7, senza `sorry`, `admit`, `native_decide`, `opaque` o assiomi custom. Solo `propext`, `Classical.choice`, `Quot.sound`.

Obiettivi: identità chiusa per catene di passi dispari con `n+1=2^r*m` e `orbit n r=3^r*m-1`, bound `2^r≤n+1` e `r≤Nat.size n`; crivello esatto modulo 4 per `0,1,2`, con sopravvivenza di `3` per ogni controesempio minimo alla discesa `Nat.size` entro 2 passi; certificato kernel ordinario per ogni `3≤n<4096` con tempo `1≤k≤60` di discesa `Nat.size` e per ogni `1≤n<4096` con arrivo a `1`; equivalenza `(∃W,WindowedBitLengthDescent W)↔CarryOverflowNonPersistence`, con `W(L)=60` valida per `Nat.size n≤12` (`n<4096`). Zero asserzioni oltre questi range finiti. Build senza warning/errori e `VERIFICATION_SIEVE.md` con tutti i `#print axioms`.
