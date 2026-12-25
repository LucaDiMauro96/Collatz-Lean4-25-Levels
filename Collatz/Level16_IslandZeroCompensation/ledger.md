1. OPEN [goal]: Realizzazione congiunta dell'obiettivo letterale Level16: bounds e pigeonhole, compensazione +2 isole/zero, 16 growth, Lyapunov e minima c_reg — problem.md
2. PROVED: D: chiusura Lyapunov generica condizionale e ricorrenza pari regolarizzata con bound w-1 debole — ultramath:smy0ap7pj/m4
3. CHECK #2 [lean]: PASS: replay diretto con 12 rapporti standard e premesse globali esplicite — ultramath:smy0ap7pj/m4
4. CHECK #2 [compute]: PASS: 557039 ricorrenze, 458738 bound e 65536 simulazioni ricalcolate — ultramath:smy0ap7pj/m4
5. PROVED [case]: Audit esterno completo: minima c_reg=13, fallimenti c=12 solo 27 e 31, bounds e 16 GrowthWitness ricalcolati — notes.md#6
6. CHECK #5 [compute]: PASS: 65533 profili reg, 131070 bound, 16825 pigeonhole e tutte le componenti di 116507 verificate — checks/independent-checks.log
7. OPEN: Certificato kernel chunkato per c_reg=13 e refutazioni della compensazione universale, senza estensione globale del bound — problem.md
8. PROVED: C: classificazione dei prefissi 00 e refutazione della discesa/accorciamento in 5 growth, piu 79->202 con crescita di entrambi — ultramath:smy0ap7pj/m2
9. CHECK #8 [lean]: PASS: log con 10 rapporti standard e lettura del prefisso; replay integrato richiesto — ultramath:smy0ap7pj/m2
10. CHECK #8 [compute]: PASS: due audit indipendenti su tutte le 16 righe, i 5 fallimenti e 79->202 — ultramath:smy0ap7pj/m2
11. REFUTED #1: L'obiettivo letterale Level16 e falso: la disgiunzione discesa/accorciamento fallisce in 5 growth e in 79->202, dal componente C #8 — checks/literal-refutation.md
12. CHECK #11 [lean]: PASS: refutazioni Lean dei 5 GrowthWitness e di 79->202 con soli assiomi standard — ultramath:smy0ap7pj/m2
13. CHECK #11 [compute]: PASS: tutti i 16 growth e i valori 79->202 ricalcolati da due algoritmi indipendenti — checks/independent-checks.log
14. CHECK #11 [model]: PASS: clean copy e prefisso verificati; REFUTED non nega i teoremi corretti o c_reg — checks/literal-refutation-model.md
15. PROVED: A: bounds strutturali sharp e pigeonhole interno piu forte n!=0 e Z>=I — ultramath:smy0ap7pj/m3
16. CHECK #15 [lean]: PASS: log con 14 rapporti standard e induzione p<size verificata; replay integrato richiesto — ultramath:smy0ap7pj/m3
17. CHECK #15 [compute]: PASS: un milione di input e 402193 premesse forti con doppio zero verificato — ultramath:smy0ap7pj/m3
18. PROVED: B: decomposizione Int esatta e refutazione della compensazione universale in sei passi e due GrowthWitness — ultramath:smy0ap7pj/m1
19. CHECK #18 [lean]: PASS: replay diretto con 12 rapporti standard; tutti i 16 endpoint verificati — ultramath:smy0ap7pj/m1
20. CHECK #18 [compute]: PASS: decomposizioni e tutti i casi +2 ricalcolati, inclusi zero=0,-3,+1 — ultramath:smy0ap7pj/m1
21. PROVED: G: audit indipendente dei dati con 17 rapporti standard e due implementazioni concordanti su primitive, growth e transizioni — ultramath:smy0ap7pj/m5
22. CHECK #21 [lean]: PASS: replay diretto con 17 rapporti standard e refutazione dei valori non canonici — ultramath:smy0ap7pj/m5
23. CHECK #21 [compute]: PASS: primitive per n<65536, 80 transizioni, segni 10 neg/1 zero/5 pos e 8 occorrenze violate — ultramath:smy0ap7pj/m5
24. PROVED: F: audit avversariale API e refutazioni di compensazione, edge case, ricorrenze non protette e prefissi — ultramath:smy0ap7pj/m6
25. CHECK #24 [lean]: PASS: replay diretto con 21 rapporti standard; leading zero e compensazioni verificati — ultramath:smy0ap7pj/m6
26. CHECK #24 [compute]: PASS: 4219 passi +2 con 1741 fallimenti, tutti i growth e 79->202 ricalcolati — ultramath:smy0ap7pj/m6
27. PROVED [case]: E: certificato kernel finito RegWorks 13, refutazione c=12 e minima costante intera 13 sull'intervallo richiesto — ultramath:smy0ap7pj/m8
28. CHECK #27 [lean]: PASS: build ordinaria E con 276 rapporti standard e verifica coordinator delle forme finite_reg_c13 e IsLeast — work/integration/checks/finite-standalone-build.log
29. CHECK #27 [compute]: PASS: 65533 testimoni, 256 chunk, copertura completa, CSV e primi tempi ricalcolati; c=12 fallisce solo a 27 e 31 — checks/integration-review.md
30. PROVED #7: H: modulo integrato autonomo con A B C D F ed E, refutazioni esplicite, chiusura solo condizionale e nessun drift globale — work/integration/Collatz/Level16_IslandZeroCompensation/proof.md
31. CHECK #30 [lean]: PASS: build integrata exit 0, zero errori o warning e 423 su 423 rapporti con soli assiomi standard — work/integration/checks/build.log
32. CHECK #30 [compute]: PASS: 16 GrowthWitness, cinque fallimenti prefisso, valori 116507, chunk e manifest verificati dal coordinatore — checks/integration-review.md
33. CHECK #30 [model]: PASS: lettura indipendente di quantificatori, premesse globali, prefisso Option, ricorrenza pari e portata finita; nessun gap trovato — checks/integration-review.md
- checkpoint after #33: progress
34. CHECK #30 [lean]: PASS: build diretta e due build Lake completate, 8723 e 8735 job, audit importato 423 su 423 e KeyStatements 23 su 23 senza diagnostici — checks/final-build-summary.log
