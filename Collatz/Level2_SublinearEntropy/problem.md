# Collatz — Livello 2, contrazione sub-lineare di Korec

Formalizzare in Lean 4/Mathlib, senza `sorry`, `admit`, `native_decide` o assiomi custom: entropia binaria di Shannon e bound binomiale; coda esponenziale; conteggio dei prefissi su `ZMod (2^k)` e intervallo diadico; stima di Lyapunov sub-lineare; decadimento esponenziale dei cattivi per `thetaKorec < theta < 1`; operatori `BoxQuantDyadic` e `BoxAsDyadic`. Solo assiomi standard, zero errori/warning, output reale `#print axioms` e documentazione [def]/[P]/[C]/[H].

## Correzioni di soglia registrate durante il lavoro

1. Una prima avvertenza del coordinatore proponeva `c_theta=(1-theta)log2/log3<1/2` come coda principale: **era una lettura sbagliata del segno**.
2. La dimostrazione finita corretta usa `beta(theta)=theta*log2/log3`. Per `theta>thetaKorec=log3/(2log2)` si ha `beta(theta)>1/2`. Senza discesa sub-lineare, la stima logaritmica dà una **frequenza dispari alta**, non bassa. La coda del brief con `c>1/2` è quindi corretta.
3. Nella maggiorazione uniforme `T^[k] n < 3^(S+1)` per `n<2^(k+1)`, la non-discesa dà `beta(theta)*k < S+1`, ovvero `beta(theta)-1/k < S/k`. Scegliendo `c∈(1/2,beta(theta))` e poi `k` grande si ottiene `c*k<S`, come richiesto dalla coda entropica.
4. La stima sub-lineare richiesta dal brief con il prodotto correttivo `log(1+1/(3*n^theta))` va formalizzata separatamente; il teorema asintotico può usare anche la stima uniforme più semplice, senza presentarla come la stessa disuguaglianza.

Output: `CollatzSublinearEntropy.lean`, `VERIFICATION.md`, `README.md`, build Lake e controlli finiti.
