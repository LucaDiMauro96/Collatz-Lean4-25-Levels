1. OPEN [goal]: Modulo autonomo Level12: Hamming/zeroBits/run, refutazione della falsa finestra lineare, potenziale e chiusure condizionate corrette — problem.md
2. REFUTED: LinearBitWindowCollatzConjecture e falsa: n=27 non ha alcun k con 2*cycleOdds 27 k<k; arrivo a 1 al tempo 70 con 41 dispari e margine di coda 12/13 — notes.md#2
3. REFUTED: Il certificato c=12 su 3≤n<16384 e falso: 1628 input non hanno finestra stretta; 27 e il primo e 12*size 27=60 — notes.md#3
4. CHECK #2 [compute]: PASS: doppio ricalcolo del prefisso 1..70 e della coda 1↔2; scansione esatta di 16381 input, 1628 fallimenti e massimo rapporto positivo 65/14 — checks/independent-checks.log
5. CHECK #3 [compute]: PASS: scansione completa conferma che il certificato c=12 non e dimostrabile; il primo controesempio e 27 — checks/independent-checks.log
6. CHECK #2 [lean]: PASS: controesempio kernel completo per n=27; nessun GoodTime su tutto N e solo assiomi standard — checks/window-counterexample-axioms.log
7. CHECK #3 [lean]: PASS: bitWindow_12_16384_false compila senza warning; il certificato richiesto e kernel-refutato — checks/window-counterexample-axioms.log
8. PROVED: Hamming e zeroBits: definizione Nat.popCount dai bits, invarianza pari, popCount≤size, decremento zeroBits per 2≤n e bilancio a blocchi per 0<n — ultramath:smxz2k2j1/m5
9. CHECK #8 [lean]: PASS: BitPotentialA.lean ricompilato dal coordinatore, hash 794bd86591cd1ed3ac8bc142833df134b4e3bd693923cb952fb210dce005392a e assiomi standard — checks/bit-potential-a-replay.log
10. PROVED: Ponte esatto standard/accelerato: standardOrbit n (k+cycleOdds n k)=acceleratedOrbit n k, limiti di tempo ed equivalenza delle due convergenze senza abitarle — ultramath:smxz2k2j1/m6
11. CHECK #10 [lean]: PASS: CollatzBitPotential_G ricompilato, hash 605f8941135efda9c49c4c4c2be42792a740f2a607be242b4afd15adb228fc7f, nove report standard e 2112 controlli Python — checks/standard-bridge-replay.log
12. PROVED: C: BitPotentialDriftHypothesis implica convergenza accelerata per induzione sul potenziale, convergenza standard per il ponte e Carry per arrivo a 1, senza usare il testimone di drift per Carry — work/DriftOnly.lean
13. CHECK #12 [lean]: PASS: DriftOnly.lean compila senza warning; tutte e tre le chiusure condizionate usano solo propext Classical.choice Quot.sound — checks/drift-only-axioms.log
14. PROVED: C: LinearBitWindowCollatzConjecture implica BitPotentialDriftHypothesis per eliminazione del falso al controesempio 27; implicazione valida ma vuota, drift non abitato — work/LinearToDrift.lean
15. CHECK #14 [lean]: PASS: implicazione diretta e pacchetto refutazione+implicazione compilano con soli assiomi standard; nessun witness falso aggiunto — checks/linear-to-drift.log
16. PROVED: Run pari iniziale: caratterizzazione esatta r=padicValNat 2 n per n>0, formule orbita/taglia/zeroBits e v2(n)≤zeroBits n<size n; zero separato — ultramath:smxz2k2j1/m2
17. CHECK #16 [lean]: PASS: componente C e integrazione A+C ricompilati senza warning; undici report standard e verifica Python fino a 4096 — checks/initial-even-run-integration.log
18. PROVED: E: refutazione globale della finestra lineare a 27, implicazione diretta solo vacua, drift aperto con convergenza accelerata/standard e Carry per induzione sul potenziale — ultramath:smxz2k2j1/m3
19. CHECK #18 [lean]: PASS: componente E ricompilato, hash abc8b40f6e596e5af505ad2f26f6c637fd43edcfdaf8860e6b7103e9c5b93f7c, report standard e audit Python — checks/potential-e-replay.log
20. PROVED: B: blocco di r uni finali con stati dispari, endpoint 3^r*m-1 pari, popCount/size/zeroBits/potenziale esatti e interfacce r=1..4 con non-uniformita finale — ultramath:smxz2k2j1/m8
21. CHECK #20 [lean]: PASS: componente B ricompilato, hash dd345e60b52217eb2cd16f226a4d260462fd90c2a980217cc9f24c6100ad8c9a, tredici report standard e 2048 blocchi Python — checks/trailing-ones-replay.log
22. PROVED: D: scanner e primo search certificati, sei chunk validi sotto 27 e refutazione no_goodTime_27 per ogni k; profilo completo 14753/1628 come audit numerico separato — ultramath:smxz2k2j1/m1
23. CHECK #22 [lean]: PASS: versione D revisionata ricompilata senza warning, tredici report standard e replay CSV completo; hash 3fdce059f8792497b987bfa7bbae83e0246d06af983038e687e523b481390845 — checks/window-d-replay.log
24. CHECK #22 [compute]: PASS: replay indipendente di tutte le 16381 righe, 14753 successi, 1628 assenze eterne, 19 massimizzatori a 65/14 — checks/window-d-independent.log
25. PROVED: F: audit avversario con anchor zero/uno/due, righe r=1..4, non-uniformita, same-k Carry falso a 19/35 e sparse+size drop senza potential drop a 850 — ultramath:smxz2k2j1/m7
26. CHECK #25 [lean]: PASS: audit F ricompilato senza warning, hash 06e36d5896bc91bfb53ba90a31ed6b2aa65fb8a613183428f677bb16dfd0a080 e 22 report standard — checks/adversarial-anchors-replay.log
27. CHECK #25 [compute]: PASS: due implementazioni Python complete; failure set identico, 19 leader a 65/14 e tutti i controesempi riconfermati — checks/adversarial-independent.log
28. PROVED #1: Modulo Level12 completo: Hamming/zeroBits/run/trailing-one, bilancio, refutazione di LinearBitWindow e c12, implicazione diretta vacua e chiusure non vacue dal drift; componenti #8 #16 #18 #20 #22 #25 — proof.md
29. CHECK #28 [lean]: PASS: build diretta e Lake complete, 187/187 assiomi standard, 19 simp, 5 privati, firme e refutazioni verificate dal .olean — checks/28-lean.md
30. CHECK #28 [compute]: PASS: due ricalcoli indipendenti su finestra, Hamming, run, blocchi, tempo e potenziale; 16381 profili e tutti i controesempi — checks/28-compute.md
31. CHECK #28 [model]: PASS: lettura della copia pulita da modello diverso dagli autori; nessun gap e nessuna conclusione incondizionata nascosta — checks/28-model.md
32. OPEN [goal]: Riparazione strutturale: eliminare il ponte vacuo LinearBitWindow→drift, chiarire il drift aperto e l'equivalenza zeroBits/size — problem.md
33. PROVED #32: Modulo Level12 riparato: ponte vacuo eliminato anche dall'assemblatore, drift frontiera aperta, equivalenza zeroBits/size dimostrata e componenti validi preservati — proof.md
34. CHECK #33 [lean]: PASS: assemblato e build completa 8731 job, 187/187 assiomi standard, componente LinearToDrift ripulito — checks/33-lean.md
35. CHECK #33 [compute]: PASS: ricalcolo indipendente completo e test fail-closed; equivalenza algebrica verificata — checks/33-compute.md
36. CHECK #33 [model]: PASS: revisione indipendente e replay 187/187; nessun gap — checks/33-model.md
