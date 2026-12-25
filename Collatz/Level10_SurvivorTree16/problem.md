# Level 10 — Survivor Tree 16

Creare `Collatz/Level10_SurvivorTree16/CollatzSurvivorTree16.lean`, autonomo con solo `import Mathlib`, senza modificare i Livelli 1–9, senza `sorry`, `admit`, `native_decide`, `opaque` o assiomi custom; soltanto `propext`, `Classical.choice`, `Quot.sound`.

Obiettivi: leggi `cycleOdds_add` e composizione affine a due blocchi; lifting esatto sulle fibre modulo 256 e dipendenza del residuo successivo da `n % 65536`; albero a 16 passi con `Survives16 x := 11 ≤ cycleOdds x 16`, conteggio kernel esatto e certificati efficienti; soglia uniforme sharp e riduzione congiunta di non-discesa a 8 e 16 passi; base finita certificata; ponte condizionale `HighOddDensityResidue16Conjecture` alla residua del Livello 9, a Carry e alla convergenza accelerata.

Correzioni obbligatorie rilevate dal calcolo esaustivo: l'implicazione `Survives16 x → Survives8 (x % 256)` è falsa (`x=73` ha `S8=5`, `S16=11`); `N16=6885`, quindi `N16/65536≈10.5057%`, non meno del 9%; la sola filtrazione sulle 37 fibre non copre tutti i sopravvissuti. Questi controesempi devono essere conservati e l'albero corretto deve essere certificato senza forzare il brief.

Output: build diretta e `lake build Collatz` senza errori/warning; `VERIFICATION.md` con tutti i `#print axioms` reali, attributi e apostrofi; `README.md` con panoramica dei dieci livelli e confronto quantitativo corretto; `proof.md`, gate Siege e `checks/SHA256SUMS`. Nessuna asserzione incondizionata di Collatz.
