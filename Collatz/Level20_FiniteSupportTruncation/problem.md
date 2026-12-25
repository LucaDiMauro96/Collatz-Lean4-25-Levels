# Level 20 — Finite Support Truncation

Creare `CollatzFiniteSupportTruncation.lean` autonomo con solo `import Mathlib`, senza modificare i Livelli 1–19 e senza `sorry`, `admit`, `native_decide`, `opaque`, assiomi custom o bypass del kernel; soltanto `propext`, `Classical.choice`, `Quot.sound`. Picco RSS finale ≤12 GB, certificati finiti fino a Fin(2^12), suddivisi per righe/chunk se necessario.

Obiettivi congiunti:

1. `FiniteSupportSet L k` con cardinalità `2^L` per L≤k, bit alti nulli, `FiniteSupportShell L k` con cardinalità `2^(L-1)` per L≥1 e proiezione canonica di ogni n con Nat.size n=L nell'anello corretto; caso L=0 separato.
2. Identità affine e bound della correzione per la disuguaglianza quasi-ribelle sotto Nat.size n=L≥2 e n≤orbit n k. Definizione esplicita di QuasiRebelSet L k e appartenenza dei residui per k≥L, senza confondere QuasiRebel con RebelSet.
3. Certificati ordinari `decide` per tutte le 78 coppie 1≤L≤k≤12, cardinalità delle intersezioni Shell∩Rebel e 30 coppie vuote; decomposizione esatta di RebelCount per anelli con il termine eccezionale k=0.
4. `IsMinimalCounterexample` da `NeverReachesOne`: esistenza del minimo con Nat.find, assenza di discese tramite code non raggiungenti e appartenenza condizionata a shell∩QuasiRebel e, sotto 3^S≥2^k, shell∩Rebel.
5. Build diretta e Lake senza errori/warning, tabella reale `#print axioms`, README/proof/VERIFICATION, gate Siege e manifest deterministico.

Ogni generalizzazione oltre k=12 o ogni riduzione globale dei sopravvissuti non dimostrata resta OPEN. Nessuna ipotesi residua nascosta e nessuna affermazione globale di Collatz.
