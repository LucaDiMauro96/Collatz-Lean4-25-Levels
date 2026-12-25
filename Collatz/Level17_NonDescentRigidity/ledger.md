1. OPEN [goal]: Realizzazione congiunta del Level 17: affine e bound, rigidità modulo 2^k, ostruzione non-discesa inclusa la forma stretta, certificato finito n<4096 e rilascio verificato — problem.md
2. OPEN: Forma stretta della disuguaglianza esponenziale sotto la sola non-discesa: esclude l'uguaglianza e quindi un ritorno ciclico a n; serve una prova indipendente o va lasciata aperta — problem.md
3. REFUTED #1: L'obiettivo letterale congiunto è falso: il profilo massimo non è 59 a 27; il kernel certifica IsFirstDescent 703 81 e 59<81, mentre il bound finito corretto resta separato — work/components/FiniteDescentCertificate.lean
4. CHECK #3 [lean]: PASS: componente D corretto compilato con refuto esplicito firstDescent_27_not_unique_maximum e rapporti standard verificati — checks/component-D-key-axioms.log
5. CHECK #3 [compute]: PASS: due implementazioni indipendenti confermano 27→59 ma massimo 81 a 703 e 1407 su tutti i 4093 input — checks/component-G.log
6. CHECK #3 [model]: PASS: lettura del testimone 81>59, della firstness e della distinzione fra massimo temporale e rapporto 59/5; nessuna inferenza su cicli o strictness — checks/literal-refutation.md
7. PROVED: A: identità affine esatta, positività, somma e bound sharp della correzione in Nat per ogni n e k — ultramath:smy0fiec6/m1
8. CHECK #7 [lean]: PASS: build standalone A e 31 rapporti standard — checks/component-A-axioms.log
9. CHECK #7 [compute]: PASS: 2418 orbite e 8191 parole ricalcolate con bound e uguaglianze — work/integration/affine/audit_affine.log
10. PROVED [case]: G: doppio audit indipendente dei 4093 input, delle correzioni, dei residui e del profilo massimo — ultramath:smy0fiec6/m8
11. CHECK #10 [compute]: PASS: primary e secondary concordano; 545277 prefissi e 224 estremali riprodotti — checks/component-G.log
12. PROVED [case]: D: certificato kernel finito con 16 chunk, firstness, bound 12 size, massimo 81 e refuto del massimo a 27 — ultramath:smy0fiec6/m4
13. CHECK #12 [lean]: PASS: certificato D corretto e key axiom reports standard per drop, massimo e refuto — checks/component-D-key-axioms.log
14. CHECK #12 [compute]: PASS: generatore, 4093 righe, 224 prefissi e manifest riprodotti — checks/component-D-final.log
15. PROVED: C: disuguaglianze non-discesa, criterio endpoint, forme Nat Int Q e strict solo condizionata — ultramath:smy0fiec6/m7
16. CHECK #15 [lean]: PASS: core standalone e integrato con 40 rapporti standard — checks/component-C-axioms.log
17. CHECK #15 [compute]: PASS: 3505 tuple generiche e 1625 prefissi di traiettoria verificati — work/integration/consequences/nondescent_audit.log
18. PROVED: E: controesempi chiusi per strict k zero, divisioni, criterio indebolito, bound equality e casi limite — ultramath:smy0fiec6/m5
19. CHECK #18 [lean]: PASS: EdgeArithmetic standalone e 13 controesempi integrati senza diagnostici — checks/component-E-repaired.time
20. CHECK #18 [compute]: PASS: 1649 traiettorie e 8191 parole con tutti i controesempi ricalcolati — work/integration/edges/edge_audit.log
21. PROVED: F: infrastruttura orbita e parole riparata dal coordinatore con lookup, addizione e conteggi verificati — work/integration/coordinator/OrbitWordInfrastructure.lean
22. CHECK #21 [lean]: PASS: build standalone F riparata senza errori o warning — checks/component-F-local-repair.time
23. CHECK #21 [compute]: PASS: 50243 controlli infrastruttura e audit word glue riprodotti — work/integration/orbit/audit_infrastructure.log
24. PROVED: B: equivalenza parityWord e ModEq 2^k, unicità della classe, invarianza S C e divisibilità affine — work/integration/coordinator/ParityRigidity.fragment.lean
25. CHECK #24 [lean]: PASS: A F glue e B compilati insieme senza errori o warning — checks/integration-base.time
26. CHECK #24 [compute]: PASS: 8191 classi di resto e 86012 congruenze ricalcolate dalla seconda implementazione — work/integration/numerical/data/secondary_summary.json
27. PROVED: H: integrazione autonoma completa con 213 dichiarazioni, certificato finito, refuto del massimo e distinzione OPEN strict e limite RSS — work/integration/release/INTEGRATION.md
28. CHECK #27 [lean]: PASS: build diretta e Lake, 213 rapporti installati standard e 19 key statements senza diagnostici — checks/final-build-summary.log
29. CHECK #27 [compute]: PASS: gate statico H e manifest con 4093 input, 16 chunk da al massimo 256 e copertura esatta — checks/release/static.json
30. CHECK #27 [model]: PASS: revisione indipendente delle forme e dei limiti; solo il target RSS fallisce, nessun gap matematico nascosto — checks/integration-review.md
- checkpoint after #30: progress
31. PROVED: I: specifica generale del primo evento con unicità, minimo Nat.find, ricerca sound complete e caso none — work/integration/orbit/FirstDescentSearch.lean
32. CHECK #31 [lean]: PASS: standalone I e integrazione finale con 234 rapporti standard — checks/final-build-summary.log
33. CHECK #31 [compute]: PASS: 187083 controlli su 4096 sequenze e prefissi accelerati, inclusi soundness, completezza e none — checks/component-I-data.log
