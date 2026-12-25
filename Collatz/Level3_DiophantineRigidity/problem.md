# Collatz — Livello 3, rigidità diofantea

Formalizzare in Lean 4/Mathlib, senza `sorry`, `admit`, `native_decide`, `opaque` o assiomi custom: la correzione esatta dei cicli, l'equazione di Böhm–Sontacchi in `ℕ` e `ℤ`, i casi banali, la riduzione logaritmica, ipotesi quantitative esplicite, convergenza globale condizionata e sintesi modale. Solo `propext`, `Classical.choice`, `Quot.sound`, zero errori/warning e gate Siege.

Correzioni di fedeltà: la differenza va derivata prima in `ℤ`, poi in `ℕ`; `S=1` ammette `(1,2,0)` e `(2,2,1)`, quindi `n=1` richiede `n` dispari; `BoxAsDyadic P` non implica `BoxPointwise P` per ogni `P`, e la conversione inversa va lasciata [H] o limitata a predicati specifici.
