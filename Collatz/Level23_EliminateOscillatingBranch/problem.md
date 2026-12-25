# Level 23 — Eliminate Oscillating Branch

Creare un modulo autonomo `CollatzEliminateOscillating.lean` con solo `import Mathlib`, senza modificare i Livelli 1–22, senza `sorry`, `admit`, `native_decide`, `opaque`, assiomi custom o bypass; soltanto `propext`, `Classical.choice`, `Quot.sound`, picco RSS ≤13 GB. Ogni predicato `Prop` deve essere `abbrev`, non `def`; nessun `λ`, nessun commento doc isolato, nessun argomento `simp` inutilizzato. Usare fuel/liste per i certificati finiti, non enumerazioni monolitiche.

1. Riutilizzare localmente le semantiche Level 22 e dimostrare la formula esatta di Eulero per `cycleCorrection`: somma sui tempi dispari j<k di `3^(S_k-1-S_j)*2^j`. Dimostrare il bound geometrico cross-moltiplicato e il cap naturale, il lower bound da ultimo passo dispari e il congelamento su code pari.
2. Usare la forma esatta della coda pari: dopo m passi pari `2^(k+m)*orbit(k+m)=3^(S_k)*n+C_k`, con numeratore congelato. Dimostrare che un minimale non può avere `3^(S_k)*n+C_k < 2^(k+m)*n`, perché violerebbe la non-discesa. Definire `NoCompensatedDropWindow` e dimostrare `NoCompensatedDropWindow → OscillatingNonCompensation` e la chiusura di Collatz sotto `FiniteSupportNonTrapping ∧ NoCompensatedDropWindow`, con premesse esplicite.
3. Riutilizzare i 16 certificati fuel per provare che ogni `3≤n≤4096` ha `1≤k≤150` con `3^S<2^k` e `C<(2^k-3^S)n`, senza una nuova ricerca monolitica.
4. Definire `nonCompensationCritical w = C/(2^k-3^S)+1` per parole non ribelli, provare l'equivalenza esatta con `C<gap*n`, ed enumerare ricorsivamente le parole Booleane fino a lunghezza 12 certificando per ogni profondità i massimi di `wordCorrection` e di `nonCompensationCritical`.
5. Dimostrare `3^2≡1 [MOD 8]`, `3^(2^(k-2))≡1 [MOD 2^k]` per `k≥3` e l'aggiornamento `wordCorrection (w++[b])`, come motore ciclotomico per il Livello 24.
6. Build diretta e `lake build Collatz` senza errori/warning, tabella completa `#print axioms`, README/proof/VERIFICATION, gate Siege e manifest deterministico.

`FiniteSupportNonTrapping` e `NoCompensatedDropWindow` restano OPEN. Il teorema di Collatz è condizionato a entrambe, non una prova incondizionata.
