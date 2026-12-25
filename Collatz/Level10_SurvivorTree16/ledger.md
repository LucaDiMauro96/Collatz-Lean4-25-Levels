1. OPEN [goal]: Modulo autonomo Level10: algebra a due blocchi e fibre, albero Survives16 corretto con N16=6885 e controesempi espliciti, soglie sharp e riduzione congiunta, base finita e chiusura condizionale HighOdd16-Carry-Collatz — problem.md
2. REFUTED [case]: Le implicazioni Survives16→Survives8 e N16/65536<9% sono false: x=73 ha S8=5 e S16=11; il calcolo esaustivo dà N16=6885≈10.5057% — notes.md#3
3. CHECK #2 [compute]: PASS: calcolo esaustivo indipendente conferma il controesempio x=73, N16=6885>9%, il sottoalbero 4127 e i 2758 controesempi — checks/independent-checks.log
4. PROVED: Algebra esatta a due blocchi, invarianza modulare, lifting sulle fibre e formula inversa ZMod 256 — ultramath:smxyubnc8/m1
5. CHECK #4 [lean]: PASS: BlockAlgebra ricompilato con audit 37/37, attributi e apostrofo, solo assiomi standard — ultramath:smxyubnc8/m1
6. CHECK #4 [compute]: PASS: tutti gli split su 1024 input, tutte le 65536 fibre e 2000 quozienti a 80 bit verificati — ultramath:smxyubnc8/m1
7. PROVED: Ponte condizionale sul TreeSurvives16 corretto: HighOdd16 e certificati finiti implicano residua Level9, Carry e convergenza, con converse — ultramath:smxyubnc8/m8
8. CHECK #7 [lean]: PASS: Bridge e audit pubblico ricompilati; nessuna gerarchia falsa, quantificatori current-input corretti — checks/bridge.log
9. PROVED: Soglie: rapporto sharp 3713600/6487 con cutoff uniforme 573, cutoff esatti 26/3/3 e base 3≤n<573 con k≤64 — ultramath:smxyubnc8/m4
10. CHECK #9 [lean]: PASS: Threshold ricompilato e 41/41 rapporti standard; otto chunk e controesempi 572/25/2 verificati — checks/threshold.log
11. CHECK #9 [compute]: PASS: tutti i 65536 profili affini e cinque test indipendenti; eccezioni e base ricalcolate — checks/independent-checks.log
12. PROVED: Equivalenze standard/accelerata, discesa↔convergenza e Carry↔entrambe le convergenze — ultramath:smxyubnc8/m3
13. CHECK #12 [lean]: PASS: Dynamics ricompilato e 45/45 rapporti standard; StandardView e anchors verificati — checks/dynamics.log
14. CHECK #12 [compute]: PASS: oltre un milione di embedding e due milioni di stati StandardView, discesa e hitting verificati indipendentemente — ultramath:smxyubnc8/m3
15. PROVED [case]: Censimento completo: raw N16=6885, TreeSurvives16=4127, 2758 controesempi, prova transposed-grid e forward adapter — ultramath:smxyubnc8/m2
16. CHECK #15 [lean]: PASS: tabella congelata compilata in 2:30.72; 338/338 rapporti standard, 256 chunk e 37 fibre verificati — checks/frozen-table.log
17. CHECK #15 [compute]: PASS: audit indipendente su tutte le 65536 classi, istogramma, conteggi, fibre e controesempio 73 — checks/independent-checks.log
18. PROVED: Audit avversario indipendente e secondo collegamento generico fra conteggio per fibre e Nat.count — ultramath:smxyubnc8/m6
19. CHECK #18 [lean]: PASS: AuditCounterexamples e FiberCountLink ricompilati, solo assiomi standard, apostrofo incluso — checks/fiber-count-link.log
20. CHECK #18 [compute]: PASS: forward e reverse parity-word enumeration, parent table, soglie e 570 discese piccole — checks/adversarial.log
21. PROVED #1: Modulo Level10 completo da #4, #7, #9, #12, #15, #18: algebra, fibre, albero corretto 6885/4127, soglie 573/3, base finita e chiusure condizionali, senza asserire la gerarchia falsa o Collatz — CollatzSurvivorTree16.lean
22. CHECK #21 [lean]: PASS: build diretta zero errori/warning, lake build Collatz 8717 job, lake build 8729 job, audit 540/540 con soli assiomi standard, 8 simp e 2 apostrofi — checks/21-lean.md
23. CHECK #21 [compute]: PASS: audit indipendente completo su 65536 profili, albero 4127, fibre, soglie e 570 casi piccoli — checks/21-compute.md
24. CHECK #21 [model]: PASS: sette rapporti accettati dopo verifica, audit avversario e lettura finale; integrazione m7 completata dal coordinatore, nessun gap — checks/21-model.md
25. OPEN [goal]: Riparazione strutturale: cutoff minimo esatto 2 per il certificato esistenziale, cutoff 3 solo fixed-time, converse tree/literal per ogni N₀ — problem.md
26. PROVED #25: Modulo Level10 riparato: certificati 2 e refuti 0/1, chiusure _2, converse tree/literal senza hN₀, risultati validi cutoff 3 preservati e nessuna affermazione Collatz incondizionata — proof.md
27. CHECK #26 [lean]: PASS: build diretta e completa 8731 job, audit reale 548/548 solo assiomi standard — checks/26-lean.md
28. CHECK #26 [compute]: PASS: ricalcolo completo e casi di bordo 0/1/2 confermano il cutoff minimo esistenziale 2 — checks/26-compute.md
29. CHECK #26 [model]: PASS: revisione indipendente e Probe per cutoff 2 e converse tree/literal; nessun gap — checks/26-model.md
