# Level 9 — Crivello modulo 2^8 e accoppiamento LSB–MSB

Creare il modulo autonomo `Collatz/Level9_ResidueSieve256/CollatzResidueSieve256.lean`, con solo `import Mathlib`, senza modificare i Livelli 1–8, senza `sorry`, `admit`, `native_decide`, `opaque` o assiomi custom; soltanto `propext`, `Classical.choice`, `Quot.sound`.

Obiettivi: criterio affine generale di discesa numerica modulo `2^k`; invarianza della parola di parità e del termine correttivo sulle classi modulo `2^k`; classificazione kernel completa delle 256 classi, con `Survives8 r := 6 ≤ cycleOdds r 8`, esattamente 37 sopravvissuti e 219 classi buone; riduzione per `n ≥ 505` da mancata discesa a `Survives8 (n % 256)`; gabbia LSB–MSB che trasforma discese numeriche in calo di `Nat.size`; definizione precisa dell'ostruzione residua `HighOddDensityResidue256Conjecture` e prova condizionale di `CarryOverflowNonPersistence` e della convergenza accelerata a 1.

Output richiesti: build diretto e `lake build Collatz` senza errori o warning; `VERIFICATION.md` con tutti i `#print axioms` reali, inclusi attributi e apostrofi; `README.md` con panoramica dei nove livelli e tabella dei 37 residui; `proof.md`, gate Siege e `checks/SHA256SUMS`. Nessuna asserzione incondizionata della congettura aperta.
