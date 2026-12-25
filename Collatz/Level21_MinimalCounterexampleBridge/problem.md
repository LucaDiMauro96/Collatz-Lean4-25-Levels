# Level 21 — Minimal Counterexample Bridge

Creare `CollatzMinimalBridge.lean` autonomo con solo `import Mathlib`, senza modificare i Livelli 1–20 e senza `sorry`, `admit`, `native_decide`, `opaque`, assiomi custom o bypass del kernel; soltanto `propext`, `Classical.choice`, `Quot.sound`. Picco RSS ≤12 GB. Le certificazioni per k≤12 usano enumerazioni List/Nat con equivalenza semantica verso i Finset, non filtraggi monolitici di Fin.univ.

Obiettivi congiunti:

1. Equivalenza esatta di discesa affine, lower bound della correzione per il controesempio minimale, cap/shell exclusion e bounded-odds forcing con cycleOdds→∞; nessun falso bound su C/2^k.
2. Parity word, correzione e residuo di Gauss R=-3^{-S}C modulo 2^k via Nat.gcdA: congruenza, bound e identificazione R(parityWord n k)=n per k≥Nat.size n, con shell e bit alti nulli per il minimale.
3. Per tutte le 78 coppie 1≤L≤k≤12, certificare le cardinalità delle parole ribelli il cui residuo di Gauss cade nell'anello, coerenti con Level 20 e con tutte le 30 coppie vuote.
4. Definizione esplicita di FiniteSupportNonTrapping e dimostrazione dell'implicazione: nessun minimale ha infiniti passi ribelli; dunque esistono infiniti passi non ribelli con lower bound. Non affermare NonTrapping stesso senza prova: resta una frontiera aritmetica aperta.
5. Build diretta e Lake senza errori/warning, tabella reale `#print axioms`, README/proof/VERIFICATION, gate Siege e manifest deterministico.

Nessuna dimostrazione globale di Collatz e nessuna ipotesi residua nascosta. I risultati sul predicato NonTrapping restano implicazioni condizionate; la sua verità è OPEN.
