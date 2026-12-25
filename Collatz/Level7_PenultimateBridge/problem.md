# Collatz — Livello 7, ponte penultimo

Creare `CollatzPenultimateBridge.lean` autonomo con il solo `import Mathlib`, senza modificare i Livelli 1–6 e senza `sorry`, `admit`, `native_decide`, `opaque` o assiomi custom. Usare soltanto `propext`, `Classical.choice`, `Quot.sound`.

Obiettivi richiesti: forma `cycleLogForm k S = k log 2 − S log 3`; bound superiore esplicito dipendente solo da `k,S` dall'equazione di ciclo con `n≥3` e dal bound di correzione; un principio aperto `EffectiveBakerLogLinearBound` con `K0≥12`, `c>0`, `κ>0`, minorazione `c/k^κ` per `k>K0`, `1≤S≤k`, `3^S<2^k`, insieme all'esclusione finita fino a `K0`, inteso a eliminare tutti i cicli positivi non banali; certificazione kernel estesa fino a denominatore/periodo `19`; cancellazione `Nat.size` quando `2S<k` e contrapposizione sulla densità dei passi dispari; principio aperto `CarryOverflowNonPersistence` che produca discesa e boundedness; pacchetto `PenultimateCollatzBridge` con due soli principi e teorema condizionato `level7_penultimate_implies_level8` verso `∀n,1≤n→∃m,acceleratedOrbit n m=1`.

Sono richiesti build senza warning/errori, tabella integrale `#print axioms`, `README.md`, `VERIFICATION.md`, `proof.md`, `checks/SHA256SUMS` e chiusura del gate Siege. Nessuna asserzione incondizionata di Collatz e nessuna occultazione di ipotesi residue.
