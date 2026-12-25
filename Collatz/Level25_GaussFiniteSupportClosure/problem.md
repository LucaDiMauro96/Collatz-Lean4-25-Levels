# Level 25 — Gauss Finite Support Closure

Costruire il modulo autonomo `CollatzGaussClosure.lean`, con solo `import Mathlib`, senza modificare i Livelli 1–24.

Obiettivi richiesti:

1. dimostrare la coerenza `gaussCanonicalResidue_append_eq_self_iff` fra stazionarietà del residuo sul prefisso esteso e parola di parità dell'orbita traslata;
2. dimostrare `uniform_suffix_all_true_escape` per ogni `L ≥ 2`, ogni prefisso di lunghezza `k₀` e ogni suffisso `List.replicate m true` con `m ≥ 3*k₀+L+2`, escludendo residui finali di `Nat.size = L`;
3. analizzare e dimostrare la più forte forma vera di fuga delle parole ribelli periodiche con blocchi di periodo 2 o 3 e due bit `true`, con certificati finiti fino a `k = 12`;
4. dimostrare l'equivalenza fra `FiniteSupportNonTrapping` e la forma dinamica uniforme sulle orbite per `L ≥ 13`, quindi derivare `collatz_master_theorem_25` e `no_minimalCounterexample_25` mantenendo esplicite tutte le premesse residue.

Vincoli: ZFC/Mathlib, soltanto `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, `admit`, `native_decide`, `opaque`, assiomi custom o bypass del kernel; predicati `Prop` come `abbrev`; `warningAsError true`; nessuna variabile `λ`; prove uniformi e controlli finiti soltanto a orizzonti stretti; build seriali con picco RSS ≤ 13 GB.

Nessuna ipotesi residua deve essere presentata come dimostrata. In particolare `NoCompensatedDropWindow` resta una premessa esplicita del teorema maestro, e `FiniteSupportNonTrapping` può essere usato soltanto tramite la sua equivalenza dimostrata, non affermato incondizionatamente.
