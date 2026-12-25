1. OPEN [goal]: Modulo Livello 3 completo: cicli, log-riduzione, ipotesi e convergenza condizionata, sintesi modale — problem.md
2. PROVED: Riduzione logaritmica dalla equazione intera, senza Nat subtraction ne' casi Lambda — work/components/LogReduction.lean
- checkpoint after #2: progress
3. PROVED: Sintesi modale: Pointwise implica Dyadic; inversa non universale, con controesempio e condizione failure-density — work/components/Modal.lean
- checkpoint after #3: progress
4. PROVED: Identita' esatta di Boehm-Sontacchi in Z/N/R, senza sottrazione naturale circolare — work/components/CycleEquation.lean
- checkpoint after #4: progress
5. PROVED: Bound sharp della correzione e classificazione S=1 con entrambe le soluzioni banali — work/components/OneOdd.lean
6. PROVED: Positivita' della correzione, bound ricorsivo e rapporto esplicito n/gap — work/components/CycleExtras.lean
- checkpoint after #6: progress
7. PROVED: Convergenza da orbite limitate e classificazione dei cicli, con ostruzione Baker witness-dipendente — work/components/Conditional.lean
- checkpoint after #7: progress
8. PROVED #1: Livello 3 completo per #2 #3 #4 #5 #6 #7: identita' dei cicli, bound, log-riduzione, rigidita' condizionata e sintesi modale — CollatzDiophantineRigidity.lean
9. CHECK #8 [model]: PASS: lettura di fedelta' su sottrazioni, entrambi i cicli S=1, bound, Baker witness-specifico e inversa modale; nessun gap — checks/8-read.md
10. CHECK #8 [compute]: PASS: 270 prefissi e 38 chiusi ricomputati per identita', bound, gap, log-riduzione e classificazione S=1 — checks/8-compute.md
11. CHECK #8 [lean]: PASS: Lean e Lake exit 0, zero warning, 116/116 report standard — checks/8-lean.md
12. PROVED: Audit indipendente: integrazione canonica e contromodelli alle formulazioni invalide — work/components/IndependentAudit.lean
- checkpoint after #12: progress
