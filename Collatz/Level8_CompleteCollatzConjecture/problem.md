# Collatz — Livello 8, architettura maestra

Creare `CollatzMasterArchitecture.lean` autonomo con il solo `import Mathlib`, senza modificare i Livelli 1–7 e senza `sorry`, `admit`, `native_decide`, `opaque` o assiomi custom. Usare soltanto `propext`, `Classical.choice`, `Quot.sound`.

Obiettivi: definizione canonica `AcceleratedCollatzConjecture` e `StandardCollatzConjecture`, equivalenza esatta; master equivalences fra Accelerated, CarryOverflowNonPersistence, GlobalOrbitBounded∧OnlyTrivialPositiveCycles e BoxPointwise dell'arrivo a 1; chiusura condizionata `collatz_of_diophantine_and_descent_frontier` dai dati finiti/S=1 e da EffectiveBakerLogLinearBound+SharpCorrectionComparison [H] per i cicli e LyapunovDescentHypothesis [H] per la divergenza; record `DeltaZFC_Collatz_Hierarchy` che raccoglie i risultati [P] Terras, Korec, Böhm–Sontacchi, Coherent2AdicInt, cassetto, Legendre e k≤19, isolando la frontiera [H].

Sono richiesti build senza warning/errori, tabella completa `#print axioms` inclusi attributi, `README.md`, `VERIFICATION.md`, `proof.md`, `checks/SHA256SUMS` e chiusura Siege. Nessuna asserzione incondizionata di Collatz o occultazione dei problemi aperti.
