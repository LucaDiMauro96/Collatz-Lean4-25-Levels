1. OPEN [goal]: Realizzazione congiunta dell'obiettivo letterale Level15: invarianza nei passi pari e calo 1, formula dispari +2, c=12 fino a 65536 e restanti teoremi — problem.md
2. OPEN: Modulo autonomo con formule corrette, refutazioni kernel, barriere 00, classificazione dei blocchi e chiusura condizionale — problem.md
3. OPEN: Implicazione all'esatta BitPotentialDriftHypothesis del Livello 12 oppure delimitazione formale della riduzione — problem.md
4. PROVED [case]: Audit esterno completo: c=12 fallisce solo a 31 fino a 65535, minima costante intera 13 e formule locali corrette con parita del quoziente — notes.md#7
5. CHECK #4 [compute]: PASS: 65533 profili e tutte le leggi locali ricalcolati, inclusi i controesempi telescopici — checks/independent-checks.log
6. OPEN: Certificato kernel chunkato per la costante sostitutiva c=13 e refutazioni Lean di c=12 e delle identite false — problem.md
7. PROVED: B: formula esatta del run dispari +1, bilancio P=...+2r+1 e refutazione universale della legge richiesta +2 — ultramath:smy04kdb7/m7
8. CHECK #7 [lean]: PASS: lettura del modulo e del log con 24 rapporti standard; replay integrato richiesto prima dell'installazione — ultramath:smy04kdb7/m7
9. CHECK #7 [compute]: PASS: tutti i 32768 run dispari sotto 65536 verificati indipendentemente — checks/oddrun-independent.log
10. PROVED: D: algebra esatta delle barriere 00 con shift, creazione modulo 8 e limiti delle affermazioni di persistenza — ultramath:smy04kdb7/m6
11. CHECK #10 [lean]: PASS: lettura del modulo e del log con 17 rapporti standard; replay integrato richiesto prima dell'installazione — ultramath:smy04kdb7/m6
12. CHECK #10 [compute]: PASS: 905216 controlli di identita e tutti i controesempi sulle barriere — checks/double-zero-independent.log
13. PROVED #3: Interfaccia Level12 esatta e delimitazione formale: conversione allo stesso testimone refutata, condizione sufficiente esplicita e chiusure condizionali indipendenti — ultramath:smy04kdb7/m1
14. CHECK #13 [lean]: PASS: replay diretto con 11 rapporti standard; nessuna implicazione globale non provata — checks/conditional-closure-replay.log
15. CHECK #13 [compute]: PASS: 27->31, bitPotential(1,1) 9->10, n=31 e 1600 simulazioni ricalcolate — checks/conditional-closure-independent.log
16. PROVED: G: refutazioni kernel delle identita letterali false e legge telescopica corretta con parita del quoziente — ultramath:smy04kdb7/m3
17. CHECK #16 [lean]: PASS: replay diretto con 27 rapporti standard e verifica dei casi e=0 e blocco zero — checks/adversarial-replay.log
18. CHECK #16 [compute]: PASS: 65533 input, c12={31}, c13 valida esternamente e tutte le leggi locali ricalcolate — checks/adversarial-independent.log
19. REFUTED #1: L'obiettivo letterale congiunto e falso: invarianza pari, calo 1, run +2 e telescopia senza parita sono refutati dal componente G #16 — checks/literal-refutation.md
20. CHECK #19 [lean]: PASS: i quattro controesempi sono teoremi Lean gia ricompilati con 27 rapporti standard — checks/adversarial-replay.log
21. CHECK #19 [compute]: PASS: n=2, n=6, i sei run e i casi telescopici ricalcolati senza discrepanze — checks/independent-checks.log
22. CHECK #19 [model]: PASS: clean copy e quantificatori verificati; REFUTED riguarda solo la congiunzione letterale — checks/literal-refutation-model.md
23. PROVED: A: leggi pari corrette, telescopia con parita, iff del quoziente e bilancio non divisibile con merge — ultramath:smy04kdb7/m2
24. CHECK #23 [lean]: PASS: lettura del modulo e del log con 42 rapporti standard; replay integrato richiesto — ultramath:smy04kdb7/m2
25. CHECK #23 [compute]: PASS: 917506 casi generali, 245760 merge e tutte le classi modulo 4 ricalcolate — checks/even-step-independent.log
26. OPEN: Differenza firmata di P e classificazione crescita/calo per tutti i 16 blocchi 1<=r,e<=4 — problem.md
27. PROVED: E: certificato kernel finite_c13 per 65533 input e refutazione c12 a 31, con minimalita esterna verificata — ultramath:smy04kdb7/m5
28. CHECK #27 [lean]: PASS: architettura dei 256 chunk, otto rapporti standard e 803 scansioni; replay aggiuntivo ancora in corso — ultramath:smy04kdb7/m5
29. CHECK #27 [compute]: PASS: Python e C++ riproducono tutte le 65533 righe, c12={31}, c=13 minima esterna — checks/finite-crosscheck.log
30. CHECK #27 [lean]: PASS: replay completo del coordinatore exit 0 in 21:12.15, zero warning e otto rapporti standard — checks/finite-replay.log
31. CHECK #23 [lean]: PASS: replay diretto del componente A con 42 rapporti standard e zero warning — checks/even-step-replay.log
32. PROVED #26: C: differenza firmata di P, test di soglia e tutti e tre i segni per ognuno dei 16 residui; nessuna partizione per solo residuo — ultramath:smy04kdb7/m8
33. CHECK #32 [lean]: PASS: replay diretto con 23 rapporti standard; formula Int e soglia verificate — checks/block-replay.log
34. CHECK #32 [compute]: PASS: 15360 controlli formula/segno e 48 testimoni, incluso (1,4,116507) con deltaP=+1 — checks/block-independent.log
35. PROVED #2: H: main autonomo completo con formule corrette, refutazioni, barriere, classificazione C, finite_c13 e chiusure condizionali — ultramath:smy04kdb7/m4
36. CHECK #35 [lean]: PASS: build standalone originale con 418/418 rapporti standard; replay nel progetto ancora richiesto — ultramath:smy04kdb7/m4
37. CHECK #35 [compute]: PASS: 15360 controlli C, 48 testimoni e 65533 profili finiti, c12={31}, minima costante 13 — checks/block-independent.log
38. CHECK #35 [lean]: PASS: replay diretto nel progetto con 418/418 rapporti standard e zero warning — checks/module-direct.log
39. PROVED #6: Certificato c13 e tutte le refutazioni richieste integrate nel main, da #7 #16 #23 #27 #35 — notes.md#23
40. CHECK #39 [lean]: PASS: replay diretto dei chunk e delle refutazioni, 418/418 assiomi standard — checks/module-direct.log
41. CHECK #39 [compute]: PASS: 65533 testimoni e 256 chunk verificati nel main installato, c12={31}, minima c=13 — checks/release/chunk-structure.log
42. CHECK #19 [lean]: PASS: build diretta, Lake Collatz 8722, build completa 8734 e 418/418 assiomi standard sul modulo installato — checks/final-lean.md
43. CHECK #19 [compute]: PASS: tutti i ricalcoli finiti, C, A, barriere, chunk e integrita confermano le refutazioni e i sostituti — checks/final-compute.md
