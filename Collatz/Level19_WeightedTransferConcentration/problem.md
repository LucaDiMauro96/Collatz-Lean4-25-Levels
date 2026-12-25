# Level 19 — Weighted Transfer and Concentration

Creare `CollatzWeightedTransfer.lean` autonomo con solo `import Mathlib`, senza modificare i Livelli 1–18 e senza `sorry`, `admit`, `native_decide`, `opaque`, assiomi custom o bypass del kernel; soltanto `propext`, `Classical.choice`, `Quot.sound`. Spazi finiti limitati a `Fin(2^K)`, `K≤6`, decomposizione sparsa per righe/vettori base. Picco diretto richiesto sotto 8,5 GB, sempre sotto 12 GB e con overhead sotto 3 GB rispetto alla baseline Mathlib.

Obiettivi congiunti:

1. Operatore `weightedTransfer K λ` con peso dispari λ e identità della funzione generatrice per k≤K; identità binomiale esatta `∑ n : Fin (2^k), λ^(cycleOdds n.val k)=(1+λ)^k` per ogni λ razionale e k naturale.
2. Soglia minima `minOddsForGrowth k`, `RebelCount k`, bound di Markov per ogni λ≥1 e k≥1, e decadimento esponenziale soltanto per pesi con fattore geometrico effettivamente <1.
3. Per K=4,6, potenza K-esima pesata di rango uno, autovalore `((1+λ)/2)^K`, e normalizzazione `2/(1+λ)` con contrazione esatta al tempo K; casi λ=3/2 e λ=2 espliciti, λ=1 distinto come non stretto.
4. Ponte fra non-discesa, identità affine e classi ribelli tramite rigidità delle parole di parità, con condizione esplicita sulla correzione C e quantificatori corretti. Nessuna ipotesi residua nascosta o affermazione globale di Collatz.
5. Build diretta e Lake senza errori/warning, picco RSS registrato, tabella reale `#print axioms`, README/proof/VERIFICATION, gate Siege e manifest deterministico.

Ogni formulazione falsa è REFUTED; ogni generalizzazione non dimostrata resta OPEN. Tutti i teoremi rilasciati sono incondizionati [P] sulle loro ipotesi esplicite, in ZFC.
