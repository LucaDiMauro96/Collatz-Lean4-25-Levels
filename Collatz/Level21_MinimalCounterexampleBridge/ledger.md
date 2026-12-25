1. OPEN [goal]: Realizzazione verificata del Level 21: discesa e correzione, cycleOdds→∞, residuo di Gauss, 78 intersezioni coerenti e implicazione NonTrapping, con NonTrapping aperto — problem.md
2. PROVED: Aritmetica affine, discesa, cap, lower bound del minimale ed esclusione shell — notes.md#6
3. PROVED: Bounded odds e cycleOdds→∞ per orbite positive senza discesa, usando #2 — notes.md#6
4. PROVED: Residuo di Gauss, congruenza, bound e ricostruzione delle parity word, usando #2 — notes.md#7
5. PROVED [case]: Le 78 cardinalità e i 30 zeri delle parole ribelli per 1≤L≤k≤12, con equivalenza List/Finset e realizzazione di ogni parola, usando #4 — notes.md#8
6. PROVED: Implicazioni NonTrapping: tempi ribelli finiti e tempi corretti non ribelli infiniti per il minimale, usando #2 e #4 — notes.md#9
7. OPEN: Verità aritmetica del predicato FiniteSupportNonTrapping — problem.md
8. PROVED #1: Realizzazione verificata del Level 21 che integra #2, #3, #4, #5 e #6, lasciando NonTrapping aperto — CollatzMinimalBridge.lean
9. CHECK #8 [lean]: PASS: build diretta e Lake, 298/298 rapporti di assiomi standard, 36/36 controlli pubblici e audit dei quantificatori — checks/8-lean.md
10. CHECK #8 [compute]: PASS: 8191 parole, 78 coppie, 30 zeri, liste complete dei residui e campioni aritmetici ri-calcolati; NonTrapping resta OPEN — checks/8-compute.md
11. CHECK #8 [model]: PASS: audit avversario indipendente m8 sul sorgente installato e sulla clean proof; nessun gap, NonTrapping OPEN — checks/8-model.md
