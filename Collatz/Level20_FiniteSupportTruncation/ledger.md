1. OPEN [goal]: Realizzazione verificata del Level 20: supporto e anelli, cattura quasi-ribelle, 78 intersezioni e decomposizione, controesempio minimale condizionato e release ZFC — problem.md
2. PROVED: Supporto e anelli: card support=2^L per L≤k, card shell=2^(L-1) per L≥1, bit alti nulli, bounds di Nat.size e proiezione canonica; L=0 vuoto — CollatzFiniteSupportTruncation.lean
3. CHECK #2 [lean]: PASS: tutte le dichiarazioni di supporto, partizione e proiezione sono incluse nella build canonica diretta e Lake — checks/key-statements.log
4. PROVED: Cattura quasi-ribelle: da affine identity e correction cap segue la disuguaglianza esplicita per Nat.size n=L≥2 e n≤orbit n k; residui in shell∩QuasiRebel per k≥L, senza implicare Rebel — CollatzFiniteSupportTruncation.lean
5. CHECK #4 [lean]: PASS: entrambi i rami del segno e la definizione QuasiRebelSet sono compilati, con il controesempio quasi≠rebel — checks/key-statements.log
6. PROVED: Tutte le 78 intersezioni Shell∩Rebel per 1≤L≤k≤12 e i 30 zeri sono certificati; decomposizione esatta di RebelCount con il termine k=0 — CollatzFiniteSupportTruncation.lean
7. CHECK #6 [lean]: PASS: 78 certificati tramite List.range'/countP, equivalenza shellRebel_inter_card_eq_natCount e decomposizione formale compilati entro 8,64 GB — checks/integration-full-no-totals.log
8. PROVED: Da NeverReachesOne segue l'esistenza del minimo IsMinimalCounterexample via Nat.find, con appartenenza condizionata a shell∩QuasiRebel e shell∩Rebel sotto 3^S≥2^k — CollatzFiniteSupportTruncation.lean
9. CHECK #8 [lean]: PASS: costruzione minimale, assenza di discese e appartenenze condizionate compilate e importate — checks/key-statements.log
10. PROVED #1: Il Level 20 è realizzato e verificato: supporto e anelli, cattura quasi-ribelle, 78 intersezioni e decomposizione, controesempio minimale condizionato e release ZFC — CollatzFiniteSupportTruncation.lean
11. CHECK #10 [lean]: PASS: build diretta e Lake, 286 rapporti standard, 25 controlli pubblici e audit statico; picco 8,64 GB — checks/10-lean.md
12. CHECK #10 [compute]: PASS: otto audit esterni rieseguiti e controllo deterministico di tutte le 78 coppie, 30 zeri, decomposizione e risorse — checks/10-compute.md
13. CHECK #10 [model]: PASS: sette soluzioni indipendenti accettate dopo build; semantica e limiti verificati senza extrapolazioni oltre k=12 — checks/10-model.md
