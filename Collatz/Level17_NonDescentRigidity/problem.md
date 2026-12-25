# Level 17 — Non-Descent Rigidity

Costruire un modulo autonomo `CollatzNonDescentRigidity.lean`, con solo `import Mathlib`, senza modificare i Livelli 1–16 e senza `sorry`, `admit`, `native_decide`, `opaque`, assiomi custom o bypass del kernel. Sono ammessi soltanto `propext`, `Classical.choice`, `Quot.sound`.

Obiettivo congiunto letterale:

1. Definire passo/orbita accelerati, conteggio dei passi dispari e correzione naturale ricorsiva; dimostrare l'identità affine esatta e il bound `C≤(3^S−2^S)*2^(k−S)` con tutti i casi limite.
2. Definire la parola di parità cronologica e dimostrare che due input hanno la stessa parola di lunghezza k se e solo se sono congrui modulo `2^k`; dedurre unicità della classe, invarianza di S/C e divisibilità `2^k∣3^S*n+C`.
3. Da una finestra di non-discesa per `n≥3`, derivare `2^k*n≤3^S*n+C`, il bound sulla differenza quando `3^S<2^k`, e il criterio di discesa sotto `2^k≥2*3^S` e `C<3^S*n`. Verificare criticamente la forma stretta `2^k<3^S*(1+C/(3^S*n))`: l'uguaglianza sotto non-discesa equivale a `acceleratedOrbit n k=n`, quindi non può essere esclusa gratuitamente senza dimostrare l'assenza di cicli non banali.
4. Certificare con kernel ordinario, al massimo 16 chunk da 256 input e solo per `3≤n<4096`, una discesa sotto n entro `12*Nat.size n`; verificare il profilo massimo, il caso n=27 e l'identità affine sui casi estremali. Obiettivo RSS richiesto sotto 5 GB, da misurare senza occultare il costo base di `import Mathlib`.
5. Build diretta e Lake senza errori/warning, rapporti completi `#print axioms`, README/proof/VERIFICATION, gate Siege e manifest deterministico.

Ogni parte falsa va refutata; ogni parte aperta resta OPEN. Nessuna ipotesi residua può essere presentata come teorema incondizionato [P].
