# Level 22 — Collatz Contradiction Closure

Creare un modulo autonomo `CollatzContradictionClosure.lean` con solo `import Mathlib`, senza modificare i Livelli 1–21, senza `sorry`, `admit`, `native_decide`, `opaque`, assiomi custom o bypass del kernel; soltanto `propext`, `Classical.choice`, `Quot.sound`, picco RSS ≤13 GB. Le dichiarazioni proposizionali devono essere `abbrev` o teoremi, non `def`; non usare `λ` come nome di variabile né argomenti `simp` inutilizzati. Per i controlli finiti usare List/Nat con equivalenze semantiche, non `Fin.univ`/`Finset.univ`.

1. Allineare localmente orbita accelerata, odd count, correzione, parity word, residuo di Gauss, ReachesOne/NeverReachesOne, minimal counterexample e FiniteSupportNonTrapping ai Livelli 20–21.
2. Dimostrare la dicotomia incondizionata fra ramo ribelle definitivo e ramo oscillante compensato, eliminare il ramo definitivo sotto FiniteSupportNonTrapping e definire OscillatingNonCompensation come seconda ipotesi esplicita.
3. Dimostrare `no_minimal_counterexample_of_bridge` e `collatz_reaches_one_of_bridge` con entrambe le frontiere come premesse esplicite. La seconda chiusura usa il minimo `Nat.find` dei testimoni non raggiungenti ≥3, escludendo endpoint 1/2 e endpoint minori ≥3.
4. Certificare con `decide` ordinario e ricerca limitata che ogni `1≤n≤4096` raggiunge 1; derivare che un minimale è ≥4097 e ha `Nat.size≥13`.
5. Formalizzare onestamente la compatibilità con i dati finiti k≤12: certificati non vacui per le soglie L=2,3,4 (K1=4,7,8), tabella esatta delle altre shell e dimostrazione che per L=5..12 non esiste un cutoff di annullamento ≤12. Non dedurre verità o consistenza globale delle due frontiere asintotiche da dati finiti.
6. Build diretta e `lake build Collatz` senza errori/warning, tabella reale `#print axioms`, README/proof/VERIFICATION, gate Siege e manifest deterministico.

Le due ipotesi ponte restano OPEN. Il teorema finale è una chiusura di Collatz **condizionata** a entrambe, non una dimostrazione incondizionata della congettura.
