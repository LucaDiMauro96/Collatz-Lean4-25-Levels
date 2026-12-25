1. OPEN [goal]: Modulo Level13: diofantea a 1 picco, esclusione r≥2 fino a 64 e generale, equazione multi-picco, K≤32 e discesa kernel per tutti gli n<65536 con c=15 — problem.md
2. PROVED: A: formula unimodale e one_peak_cycle_diophantine esatta con divisibilita, gap stretto e converse senza ipotesi extra — ultramath:smxzzexxt/m1
3. CHECK #2 [lean]: PASS: Unimodal e IntegrationCheck ricompilati senza warning; 477 prefissi e tutti i confronti indipendenti — checks/unimodal-replay.log
4. PROVED: D: discesa numerica per tutti i 65533 input n<65536 con k≤15*Nat.size n, ricerca lineare sound+first e 256 chunk bilanciati — ultramath:smxzzexxt/m3
5. CHECK #4 [lean]: PASS: build completa in 3:04.54 senza warning; tutti i chunk e accelerated_descent_below_65536 verificati — checks/finite-descent-replay.log
6. CHECK #4 [compute]: PASS: 65533 profili, massimo rapporto 59/5 solo a 27 e massimo tempo 135 solo a 35655 — checks/independent-checks.log
7. PROVED: C: identita affine generale dei cicli, C>0 e 3^S<2^K, bound sharp e n≤26017 per K≤32, esclusione kernel di ogni ritorno non banale K≤32 — ultramath:smxzzexxt/m6
8. CHECK #7 [lean]: PASS: build generale e 128 chunk in 2:05.06; solo assiomi standard e bound cross-moltiplicato — checks/general-cycles-replay.log
9. CHECK #7 [compute]: PASS: replay indipendente di 1048480 passi su 32765 input, nessun ritorno entro 32; bound esatto 26017 — checks/short-cycles-independent-replay.log
10. PROVED: E: audit dei confini con divisibilita e e≥1, zero unico punto fisso, gap a 64 non esteso ad ogni r, bound 26017 e minima costante 12 per la discesa — ultramath:smxzzexxt/m4
11. CHECK #10 [lean]: PASS: audit Lean ricompilato con soli assiomi standard; controesempi a perdita di divisibilita e sottrazione a zero verificati — checks/adversarial-lean-replay.log
12. CHECK #10 [compute]: PASS: due ricalcoli indipendenti; nessun ciclo n≥3 fino a 32, 65533 discese e costante minima 12, fallimenti a 11 solo 27 e 31 — checks/adversarial-cycles-independent.log
13. PROVED: B: esclusione incondizionata dei cicli a 1 picco per r≤64, con finestra archimedea, e unico, r=1 banale e gap/non-divisibilita certificate; all-r non asserito — ultramath:smxzzexxt/m5
14. CHECK #13 [lean]: PASS: OnePeak, OnePeakIntegrated e adapter ricompilati senza warning; 63 righe kernel e assiomi standard — checks/one-peak-integrated-replay.log
15. CHECK #13 [compute]: PASS: 63 righe Python, massimo e=38, minimo gap 2 a r=3, minimo rapporto 5/3 e CSV hash verificato — checks/one-peak-independent.log
16. PROVED: F: composizione affine multi-blocco con correzione indicizzata, C>0 e gap stretto; contromodelli che impediscono S≤68/t≤5 automatici e distinguono dati affini da orbite reali — ultramath:smxzzexxt/m2
17. CHECK #16 [lean]: PASS: AffineBlocks e contromodelli ricompilati; 23+2 report standard e 386480 equazioni di blocco indipendenti — checks/affine-blocks-replay.log
18. CHECK #16 [compute]: PASS: replay di 102400 prefissi e 386480 blocchi, famiglia astratta illimitata e fallimento Legendre effettivo confermati — checks/affine-blocks-independent.log
19. PROVED: G: doppio audit algoritmico con identita affine, MITM e replay reale; nessun ciclo n≥3 K≤32, discesa massima 135 e benchmark dei chunk — ultramath:smxzzexxt/m7
20. CHECK #19 [lean]: PASS: KernelAudit ricompilato con cinque report standard; replay completo di C/D coerente con hash e bound 26017 — checks/kernel-audit-replay.log
21. CHECK #19 [compute]: PASS: due algoritmi indipendenti per cicli e discesa, 1048480 passi senza ritorni, hash e benchmark documentati — checks/adversarial-cycles-independent.log
22. PROVED: Modulo limitato verificato: equazione unimodale, gap a 1 picco solo r≤64, identita multi-picco, nessun ciclo K≤32 e discesa n<65536; componenti #2 #4 #7 #10 #13 #16 #19 — proof.md
23. CHECK #22 [lean]: PASS: build diretta e Lake, 571/571 assiomi standard, 17 simp, zero private e firme esatte; scope limitato r≤64 — checks/22-lean.md
24. CHECK #22 [compute]: PASS: ricalcoli su gap a 64, bound 26017, 832480 casi brevi e 65533 discese, senza estensione all-r — checks/22-compute.md
25. CHECK #22 [model]: PASS: lettura del modulo limitato; nessun gap nei risultati consegnati e apertura r>64 esplicita — checks/22-model.md
26. PROVED: H: integrazione autonoma con 571 dichiarazioni pubbliche, zero private, 17 simp, zero apostrofi e tutti i componenti A-G; solo esclusione a 1 picco r≤64, nessun all-r — ultramath:smxzzexxt/m8
27. CHECK #26 [lean]: PASS: replay integrato in 4:08.04, installazione, lake env lean, lake build Collatz e lake build; 571/571 assiomi standard — checks/integrated-replay.log
