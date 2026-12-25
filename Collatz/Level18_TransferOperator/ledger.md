1. OPEN [goal]: Realizzazione congiunta del Level 18: preimmagini, dualità, identità truncTransfer e sue conseguenze, refuto mixing, valore atteso k/2, supporto finito e rilascio verificato — problem.md
2. REFUTED [case]: La contrazione e l'unicità dello stato stazionario uniforme sono false: l'estensione periodica rende truncTransfer l'identità, quindi ogni distribuzione è stazionaria e ogni vettore a media nulla è preservato — notes.md#2
3. RETRACT #2: La prima semplificazione era errata: evenPreimage non riduce in generale a r; mixing non è refutato, il calcolo esatto mostra invece stabilizzazione finita alla potenza K — checks/matrix-audit.log
4. OPEN: Mixing finito effettivo di truncTransfer: dimostrare per K=4,6 che la potenza K-esima della matrice è la proiezione uniforme, mentre la potenza K-1 non lo è — checks/matrix-audit.log
5. PROVED #4: Per K=4,6, la potenza K-esima di truncMatrix è la proiezione uniforme e la potenza K-1 non lo è; il primo tempo di mixing è esattamente K — work/MatrixMixing.inc.lean
6. CHECK #5 [lean]: PASS: build diretta integrata, zero errori/warning, quattro certificati di potenza e non-uniformità, RSS 7.685.332.992 byte — checks/4-lean.md
7. CHECK #5 [compute]: PASS: ricalcolo razionale esatto con la stessa convenzione matriciale, prime potenze uniformi K=1..6 e testimoni input=output=2 — checks/4-compute.md
8. REFUTED #1: L'obiettivo letterale congiunto è refutato: truncTransfer non è l'identità e il mixing non è assente; da #5 e dalla release verificata segue invece il mixing finito esatto per K=4,6, con tutte le componenti corrette installate — CollatzTransferOperator.lean
9. CHECK #8 [lean]: PASS: build diretta e Lake, 212 rapporti standard, 31 controlli pubblici e audit statico; identità refutata e mixing certificato — checks/8-lean.md
10. CHECK #8 [compute]: PASS: cinque ricalcoli esterni e controllo di release, inclusa la correzione della convenzione trasposta e i testimoni al tempo K-1 — checks/8-compute.md
11. CHECK #8 [model]: PASS: audit indipendente dello swarm su componenti, semantica, controesempi e scope; nessun gap nella formulazione corretta — checks/8-model.md
