# Level 18 — Transfer Operator

Creare `CollatzTransferOperator.lean` autonomo con solo `import Mathlib`, senza modificare i Livelli 1–17 e senza `sorry`, `admit`, `native_decide`, `opaque`, assiomi custom o bypass del kernel; soltanto `propext`, `Classical.choice`, `Quot.sound`. Spazi finiti limitati a `Fin(2^K)` con `K≤6`, overhead richiesto sotto 1,5 GB oltre la baseline Mathlib e picco totale sotto 8,5 GB.

Obiettivo congiunto:

1. Coerenza della mappa accelerata proiettata modulo `2^K` e due controimmagini esatte, una pari e una dispari, con esistenza/unicità e limiti.
2. Operatori Koopman e transfer su `ℚ`, dualità esatta e invarianza della densità uniforme.
3. Operatore `truncTransfer` ottenuto per estensione periodica e transfer. Verificare massa/positività/stazionarietà e calcolare la struttura effettiva. La prima ipotesi che entrambe le controimmagini riducessero a r era errata: `evenPreimage=2*r` non è in generale congruente a r modulo `2^K`. L'audit esatto mostra invece che la potenza K-esima è la proiezione uniforme, con stabilizzazione finita da certificare per K=4,6; non va confusa con una contrazione istantanea.
4. Valore atteso uniforme `cycleOdds n k=k/2` in `ℚ` e proiezione di supporto finito per ogni n positivo con `Nat.size n≤K`, con bit alti nulli e unicità.
5. Build diretta e Lake senza errori/warning, picco RSS registrato, tabella reale `#print axioms`, README/proof/VERIFICATION, gate Siege e manifest deterministico.

Ogni parte falsa è REFUTED; ogni parte non dimostrata resta OPEN. Nessun drift globale o Collatz incondizionato.
