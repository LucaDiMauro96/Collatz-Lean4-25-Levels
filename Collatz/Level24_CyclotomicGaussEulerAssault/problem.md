# Level 24 — Cyclotomic Gauss–Euler Assault

Creare un modulo autonomo `CollatzGaussEulerAssault.lean` con solo `import Mathlib`, senza modificare i Livelli 1–23, senza `sorry`, `admit`, `native_decide`, `opaque`, assiomi custom o bypass; soltanto `propext`, `Classical.choice`, `Quot.sound`, picco RSS ≤13 GB. Predicati `Prop` come `abbrev`, nessun `λ`, nessun commento doc isolato, nessun argomento `simp` inutilizzato. Preferire prove uniformi in L,k.

1. Dimostrare la formula critica corretta per ogni `k≥4`: `3^(2^(k-3)) ≡ 1+2^(k-1) [MOD 2^k]` e la non-congruenza a 1. Documentare esplicitamente il controesempio `k=3` della formula richiesta originariamente: `3≢5 [MOD 8]`. Trattare `k=3` separatamente e ottenere per ogni `k≥3` l'ordine massimo `2^(k-2)` e l'iniettività delle potenze `3^j mod 2^k` per `0≤j<2^(k-2)`.
2. Dimostrare le leggi uniformi del residuo di Gauss: formula per `gaussCanonicalResidue_snoc_false`, congruenza per `gaussCanonicalResidue_snoc_true_congr` e stazionarietà del bit `true` esattamente quando l'input successivo è dispari.
3. Dimostrare `R(List.replicate k true)=2^k-1` e l'impossibilità per ogni `Nat.size n=L≥2` di avere `parityWord n k=replicate k true` per `k≥L+1`.
4. Dimostrare il criterio uniforme di discesa di Eulero per minimali di size L≥13 e la fascia di compensazione `(2^k-3^S)*2^(L-1+S)≤(3^S-2^S)*2^k`, con versione per code pari a k+m. Usare solo identità additive e cap esatti.
5. Assemblare `collatz_master_theorem_24 : FiniteSupportNonTrapping → NoCompensatedDropWindow → ∀ n≥1, ReachesOne n`, mantenendo entrambe le frontiere esplicite e i certificati 4096/size13 disponibili.
6. Build diretta e `lake build Collatz` senza errori/warning, tabella completa `#print axioms`, README/proof/VERIFICATION, gate Siege e manifest deterministico.

Le due premesse asintotiche restano OPEN. Il teorema maestro è condizionato, non una prova incondizionata di Collatz.
