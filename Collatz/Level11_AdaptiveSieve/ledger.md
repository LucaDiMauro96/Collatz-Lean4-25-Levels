1. OPEN [goal]: Modulo autonomo Level11: algebra a tre stadi, TreeSurvives24 con conteggio corretto 559690 e confutazione <3%, soglie sharp e riduzione congiunta, base finita, Mersenne/run e chiusura condizionale lineare — problem.md
2. REFUTED [case]: Il bound TreeN24*100<3*16777216 è falso: TreeN24=559690≈3.336012%, verificato sia sulle 4127×256 fibre sia su tutto 2^24 — notes.md#2
3. CHECK #2 [compute]: PASS: censimento diretto completo 2^24 e filtrazione 4127×256 confermano TreeN24=559690 e la decomposizione per A — checks/full-census24.log
4. PROVED: Bilancio bit: even toglie un bit, odd aggiunge al massimo uno; size(orbit n k)+k≤size n+2*S_k e 2*S_k<k implica calo di taglia e Windowed/Carry — work/BitBalance.lean
5. CHECK #4 [lean]: PASS: BitBalance.lean compila warningAsError in 3.55 s senza errori o warning — checks/bit-balance.log
6. CHECK #4 [compute]: PASS: per n<4097 e k≤24 il bilancio e la conseguenza 2*S_k<k sono ricalcolati con interi arbitrari; Mersenne/adattivo verificati — checks/independent-checks.log
7. PROVED: Conteggio kernel TreeN24=559690 con 64 blocchi da 1024 genitori, refutazione del 3%, margine 5637352 e bound sotto il 4% — work/TreeCountOnly.lean
8. CHECK #7 [lean]: PASS: TreeCountOnly.lean compila senza errori o warning; 64/64 blocchi e TreeN24_exact verificati in 4:46.94, RSS massimo 8178380 KB — checks/tree-count-only.log
9. CHECK #2 [lean]: PASS: il teorema treeN24_not_below_three_percent refuta nel kernel il bound del 3%; anche il margine esatto e il bound del 4% compilano — checks/tree-count-only.log
10. PROVED #1: Modulo Level11 autonomo completo: algebra a tre stadi, riduzione congiunta e soglia sharp 3019, base finita entro 81, TreeN24=559690 con refutazione del 3% e bound del 4%, Mersenne/run, bilancio per #4 e chiusura condizionale lineare senza abitare [H] — proof.md
11. CHECK #10 [lean]: PASS: build diretta e Lake, 504/504 assiomi standard, enunciati esatti dal .olean, nessun costrutto vietato — checks/10-lean.md
12. CHECK #10 [compute]: PASS: ricalcolo indipendente di albero/conteggio/soglie/base, boundary avversari, run e 133120 controlli di bilancio lineare — checks/10-compute.md
13. CHECK #10 [model]: PASS: lettura della copia pulita da modello diverso da m4; nessun gap; quantificatori e chiusura solo condizionale verificati — checks/10-model.md
14. RETRACT #6: Il log numerico originario e stato sovrascritto dall audit finale dell albero; la verifica del bilancio e registrata di nuovo dal replay separato — checks/10-compute.md
15. CHECK #4 [compute]: PASS: replay separato con 51712 controlli di bilancio, 30921 casi sparsi, 1025 testimoni adattivi e contromodelli a zero — checks/bit-balance-independent.log
16. OPEN [goal]: Riparazione strutturale: eliminare tutte le chiusure dalla falsa finestra lineare e mantenere solo la confutazione a 27 oltre ai risultati validi — problem.md
17. PROVED #16: Modulo Level11 riparato: sette chiusure vacue eliminate, confutazione standalone di LinearBitWindow a 27, bit balance/equivalenze/certificati e helper validi preservati — proof.md
18. CHECK #17 [lean]: PASS: build diretta e completa 8731 job, audit reale e replay 501/501 solo assiomi standard — checks/17-lean.md
19. CHECK #17 [compute]: PASS: ricalcolo completo dell'albero e verifica del prefisso/ciclo di 27 che confuta la finestra — checks/17-compute.md
20. CHECK #17 [model]: PASS: revisione indipendente e replay della confutazione; helper validi conservati, nessun gap — checks/17-model.md
