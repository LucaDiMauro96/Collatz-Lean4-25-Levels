1. OPEN [goal]: Modulo Level14: taglio posizionale, barriera 00, semantica delle isole, contrazione kernel per tutti gli n<16384 con c=15 e chiusura condizionale — problem.md
2. PROVED: A: formula posizionale esatta e carry in {0,1,2}, con enunciati generali e caso dispari — ultramath:smy01hjv4/m1
3. CHECK #2 [lean]: PASS: ricompilazione warningAsError e 11 rapporti con soli assiomi standard — ultramath:smy01hjv4/m1
4. CHECK #2 [compute]: PASS: replay di 245760 identita e 114688 controlli dispari — ultramath:smy01hjv4/m1
5. PROVED: E: drift negativo uniforme implica entrambe le formulazioni di convergenza, senza abitare il drift — ultramath:smy01hjv4/m8
6. CHECK #5 [lean]: PASS: induzione ben fondata e simulazione standard ricompilate, tre rapporti con soli assiomi standard — ultramath:smy01hjv4/m8
7. PROVED [case]: Audit numerico finito: P=size+popCount+bitIslands decresce per tutti gli n<16384 entro c=15, con tabelle complete per 19,27,850 — notes.md#5
8. CHECK #7 [compute]: PASS: due implementazioni concordano su 16381 input e su tutti gli anchor; resta escluso il salto da CSV a certificato Lean — checks/7-compute.md
9. OPEN: Certificato kernel ordinario chunkato della contrazione di P e prove Lean della semantica XOR/run e della barriera 00 — problem.md
10. PROVED: B: barriera 00 con quoziente /4, formula testBit sopra p+2 e indipendenza dai bit bassi per un passo affine — ultramath:smy01hjv4/m5
11. CHECK #10 [lean]: PASS: forma normale e Nat.testBit_two_pow_mul_add verificati; sette rapporti standard e nessuna estensione all'orbita — ultramath:smy01hjv4/m5
12. CHECK #10 [compute]: PASS: replay di 4608 tagli e 1280 casi doppio zero, inclusi i controesempi di scope — ultramath:smy01hjv4/m5
13. PROVED: C: semantica esatta delle transizioni XOR, relazione con i run massimali, zero iff e formule locali — ultramath:smy01hjv4/m6
14. CHECK #13 [lean]: PASS: ricorrenze little-endian e identita t+n%2=2r ricompilate; 11 rapporti standard — ultramath:smy01hjv4/m6
15. CHECK #13 [compute]: PASS: tutti gli n<16384 con due implementazioni dei run e anchor 19,27,850 — ultramath:smy01hjv4/m6
16. PROVED: D: certificato kernel chunkato della contrazione di P per tutti i 16381 input e test espliciti 19,27,850 — ultramath:smy01hjv4/m3
17. CHECK #16 [lean]: PASS: replay Lean completo exit 0 in 204.42s, 127 chunk e copertura induttiva verificati, assiomi standard — checks/finite-certificate-replay.log
18. CHECK #16 [compute]: PASS: 3194850 tempi ricalcolati, chunk e 303 righe obbligatorie concordanti — checks/finite-certificate-independent.log
19. PROVED: G: API indipendente per chunk con soundness condizionata e audit algoritmico completo del candidato D — ultramath:smy01hjv4/m4
20. CHECK #19 [lean]: PASS: replay isolato con 18 rapporti standard; premessa checkContractionChunk preservata — checks/independent-api-replay.log
21. CHECK #19 [compute]: PASS: due implementazioni, 3194850 record, 64 digest e 16381 righe candidate verificate — checks/independent-api-release.log
22. PROVED #9: Sottogoal tecnico: barriera 00, semantica XOR/run e contrazione kernel finita sono dimostrati da #10 #13 #16 — notes.md#10
23. CHECK #22 [lean]: PASS: replay distinti dei tre componenti e scope esplicito — checks/22-lean.md
24. CHECK #22 [compute]: PASS: audit numerici indipendenti concordanti su tutti i range dichiarati — checks/22-compute.md
25. PROVED: F: audit avversariale con ostruzioni pure, controesempio orbita e distinzione fra calo del potenziale e discesa di valore — ultramath:smy01hjv4/m2
26. CHECK #25 [lean]: PASS: tre moduli ricompilati, 18 rapporti standard, nessun costrutto vietato — checks/adversarial-source-audit.log
27. CHECK #25 [compute]: PASS: 16381 righe, 127 chunk effettivi e 303 righe obbligatorie senza mismatch; relazione XOR/run fino a 65535 — checks/adversarial-d-audit.log
28. PROVED: H: modulo autonomo integrato con taglio, barriera 00, isole, contrazione finita e chiusura condizionale — ultramath:smy01hjv4/m7
29. CHECK #28 [lean]: PASS: replay standalone completo exit 0, 352/352 assiomi standard, 5 simp, zero private/apostrofi — checks/integrated-release-replay.log
30. CHECK #28 [compute]: PASS: 127 chunk, 16381 ingressi coperti e 136 siti decide classificati; nessun decide globale nel teorema finale — work/integration/checks/release/chunk-structure.json
31. PROVED #1: Modulo Level14 installato e verificato: tutti i cinque risultati richiesti, senza drift globale o Collatz incondizionato, da #2 #5 #22 #28 — proof.md
32. CHECK #31 [lean]: PASS: build diretta, Lake Collatz 8721, build completa 8733 e 352/352 assiomi standard sul modulo installato — checks/31-lean.md
33. CHECK #31 [compute]: PASS: ricalcoli completi di 16381 input, 3194850 tempi, 127 chunk, anchor e integrita dei dati — checks/31-compute.md
34. CHECK #31 [model]: PASS: lettura della clean copy e del sorgente, quantificatori e premesse corretti, nessun gap — checks/31-model.md
