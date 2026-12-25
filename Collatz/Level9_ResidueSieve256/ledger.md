1. OPEN [goal]: Modulo autonomo Level9: affine e invarianza modulo 2^k, classificazione kernel 37/219, riduzione n≥505, gabbia Nat.size e chiusura condizionale Windowed/Carry-Collatz, con verifica completa — problem.md
2. PROVED [case]: Censimento kernel: 37 residui Survives8 e 219 classi buone su 256, tabella dei profili, otto eccezioni piccole e 502 testimoni con k≤59 — work/NumericalAudit.lean
3. CHECK #2 [lean]: PASS: NumericalAudit.lean ricompilato warningAsError; audit 31/31 con soli propext e Quot.sound — checks/numerical-audit.log
4. CHECK #2 [compute]: PASS: ricomputazione indipendente di tutti i profili, conteggi, soglie, testimoni e controesempi — checks/independent-checks.log
5. PROVED: Identità affine e invarianza modulo 2^k, criterio critico, bound sharp e cutoff sufficienti 130/505 — ultramath:smxyrsya3/m8
6. CHECK #5 [lean]: PASS: AffineCore.lean ricompilato warningAsError e audit completo degli assiomi standard — checks/affine-core.log
7. CHECK #5 [compute]: PASS: identità e discese verificate indipendentemente per ogni n<20000 — checks/affine-python.log
8. PROVED: Riduzione totale: non-discesa a 8 passi implica Survives8 per n≥26 e per n≥505; caratterizzazione iff con le otto eccezioni — ultramath:smxyrsya3/m5
9. CHECK #8 [lean]: PASS: IntegratedThreshold.lean ricompilato warningAsError; soglia 26, corollario 505 e rapporto 1688/13 verificati — checks/integrated-threshold.log
10. CHECK #8 [compute]: PASS: ratio bound, eccezioni e caratterizzazione ricalcolati su tutta la tabella e per n<5000 — checks/threshold-python.log
11. PROVED: Gabbia fixed-band: da certificati size-or-value ad ogni restart segue calo positivo di Nat.size, con varianti bounded-gap — ultramath:smxyrsya3/m1
12. CHECK #11 [lean]: PASS: SizeCage.lean e 23 rapporti pubblici verificati con warningAsError e soli assiomi standard — checks/size-cage-verify.log
13. PROVED: Compatibilità modulare 256→64→16→1, consumo esatto dei bit e trasporto affine sulle fibre — ultramath:smxyrsya3/m3
14. CHECK #13 [lean]: PASS: LevelCompatibility e AffineTransportAdapter ricompilati; 42+2 rapporti con soli assiomi standard — checks/level-compatibility.log
15. CHECK #13 [compute]: PASS: 68985 controlli modulus, 9216 profili, 4608 identità e 2044 trasporti indipendenti — checks/compatibility-python.log
16. PROVED: Audit avversario: soglie e base verificate; modello 4↔5 refuta l'inferenza da eventi buoni e fascia fissa a Carry — ultramath:smxyrsya3/m7
17. CHECK #16 [lean]: PASS: NumericalAudit e Countermodels ricompilati, audit 31/31 e 8/8 con assiomi permessi — checks/countermodels.log
18. CHECK #16 [compute]: PASS: tutti i calcoli aritmetici, combinatori e controesempi indipendenti superati; manifest del membro verificato — checks/adversarial-python.log
19. PROVED #1: Modulo Level9 completo da #2, #5, #8, #11, #13, #16: affine e invarianza, classificazione 37/219, riduzioni 505/130/26, gabbia Nat.size e chiusure condizionali Carry-Collatz; nessuna ipotesi residua abitata — CollatzResidueSieve256.lean
20. CHECK #19 [lean]: PASS: build diretta zero errori/warning, lake build Collatz 8716 job, lake build 8728 job, audit reale 341/341 con soli assiomi standard, 16 attributi e 3 apostrofi — checks/19-lean.md
21. CHECK #19 [compute]: PASS: tre implementazioni indipendenti verificano 256 profili, 37/219, tutti i bound, 502 casi piccoli, invarianza multi-quoziente e controesempi — checks/19-compute.md
22. CHECK #19 [model]: PASS: tutti gli 8 rapporti dello sciame accettati dopo lettura e ricompilazione; quantificatori e forza residua verificati, nessun gap — checks/19-model.md
23. CHECK #19 [lean]: PASS: modulo finale 3276 righe con bound one-step k≤2^(s-1), build diretta e Lake zero errori/warning, audit reale 342/342 con soli assiomi standard — checks/23-lean.md
24. OPEN [goal]: Riparazione strutturale: eliminare la frontiera good-visit/non-growth confutata e tutti i bridge vacui, conservando HighOddDensity e i risultati validi — problem.md
25. PROVED #24: Modulo Level9 riparato: refuto legacy a 505, nessuna API good-visit/non-growth o bridge vacuo; HighOddDensity è l'unica frontiera residua e i risultati validi sono preservati — proof.md
26. CHECK #25 [lean]: PASS: modulo riassemblato, build completa 8731 job e audit reale 338/338 solo assiomi standard — checks/25-lean.md
27. CHECK #25 [compute]: PASS: ricalcolo indipendente completo e valori 505→758 con size 9→10 confermano il refuto — checks/25-compute.md
28. CHECK #25 [model]: PASS: revisione indipendente e replay 338/338 della patch; nessun gap — checks/25-model.md
