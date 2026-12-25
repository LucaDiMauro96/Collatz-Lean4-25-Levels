# Level 13 — Cycle Exclusion

Creare `Collatz/Level13_CycleExclusion/CollatzCycleExclusion.lean`, autonomo con solo `import Mathlib`, senza modificare i Livelli 1–12, senza `sorry`, `admit`, `native_decide`, `opaque`, `unsafe` o assiomi custom; soltanto `propext`, `Classical.choice`, `Quot.sound`.

Obiettivi: formula esatta del blocco unimodale `(r,e)` e `one_peak_cycle_diophantine`; esclusione incondizionata dei cicli a 1 picco per `n≥3`, con caso `r=1`, intervallo archimedeo e verifica kernel fino a `r=64`; equazione generale multi-picco `(2^K-3^S)n=C_cycle>0`, con `3^S<2^K` e `n≤C_cycle/(2^K-3^S)`; assenza di cicli accelerati `K≤32` per `n≥3`; certificazione kernel della discesa numerica per ogni `3≤n<65536` con `1≤k≤15*Nat.size n` e `acceleratedOrbit n k<n`.

Tutti i teoremi sui cicli e sulle discese finite devono essere incondizionati [P]. Nessuna ipotesi [H] per i cicli. Non abitare Collatz globalmente.

Nota metodologica per il possibile Livello 14: valutare l'idea `S≤68`/`t≤5` solo dopo aver verificato quali equazioni e quali bound indipendenti risultano dal Livello 13; nessuna asserzione aperta va anticipata come teorema.
