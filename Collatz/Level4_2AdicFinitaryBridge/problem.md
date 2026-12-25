# Collatz — Livello 4, ponte 2-adico e finitario

Formalizzare in Lean 4/Mathlib, senza `sorry`, `admit`, `native_decide`, `opaque` o assiomi custom: proiezioni `ZMod (2^k)`, residuo di Eulero–Lagarias e formula chiusa, stati coerenti, iniezione e dinamica di `ℕ`, caratterizzazione finitaria, equazione globale dei cicli, semantica ergodica/finitaria e chiusura condizionata al Livello 5. Solo assiomi standard, zero errori/warning, output reale `#print axioms` e gate Siege.

Vincoli di fedeltà: coerenza completa verso il basso; gap positivo esplicito per l'equivalenza razionale; nessuna inversa modale universale; la chiusura richiede anche `LyapunovDescentHypothesis`, perché la soglia puntuale non era stata dimostrata nei livelli precedenti.
