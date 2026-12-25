# Level 11 — Adaptive Sieve

Creare `Collatz/Level11_AdaptiveSieve/CollatzAdaptiveSieve.lean`, autonomo con solo `import Mathlib`, senza modificare i Livelli 1–10, senza `sorry`, `admit`, `native_decide`, `opaque` o assiomi custom; soltanto `propext`, `Classical.choice`, `Quot.sound`.

Obiettivi: algebra a tre stadi e lifting sulle fibre; `Survives24 x := 16 ≤ cycleOdds x 24` e `TreeSurvives24` come congiunzione dei tre livelli; conteggio kernel esatto e prova transposed-grid sulle 4127 fibre genitori; soglia uniforme sharp e riduzione congiunta di non-discesa a 8, 16 e 24 passi; base finita certificata; ostruzione fissa di Mersenne e testimone pari entro `Nat.size n`; run dispari massimali e bilancio `Nat.size (orbit n k)+k≤Nat.size n+2*S_k`; criterio `2*S_k<k` e chiusura condizionale dell'orizzonte lineare a Windowed, Carry, convergenza accelerata e standard.

Correzione obbligatoria: il bound `TreeN24*100 < 3*16777216` e' falso. Calcolo diretto completo e filtrazione sulle 4127×256 fibre danno `TreeN24=559690`, densita' `3.336012363433838%`. Questo controesempio va conservato; non va dimostrato il bound <3%.

Output: build diretta e `lake build Collatz` senza errori/warning; `VERIFICATION.md` con tutti i `#print axioms` reali, attributi e apostrofi; `README.md` con panoramica degli 11 livelli e confronto quantitativo corretto; `proof.md`, gate Siege e `checks/SHA256SUMS`. Nessuna asserzione incondizionata di Collatz.
