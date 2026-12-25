1. OPEN [goal]: Modulo Livello 7 autonomo con bound diofantei corretti, certificato fino a 19, riduzione Carry e ponte onesto a due principi verso Level 8 — problem.md
2. PROVED: Bound unificato height-free corretto e contromodello kernel all'inferenza Baker senza confronto aggiuntivo — work/components/DiophantineAudit.lean
3. OPEN: Verificare se EffectiveBakerLogLinearBound con la sola esclusione finita possa implicare OnlyTrivialPositiveCycles; manca il confronto superiore-inferiore per i cicli effettivi — notes.md#2
4. PROVED: Esclusione kernel di ogni ritorno accelerato positivo non banale con 1≤k≤19, con bound n≤582 e 11020 casi effettivi — work/components/SmallPeriod19.lean
5. PROVED: Carry produce cancellazione bit, discesa stretta, boundedness, Level 8 e l'equivalenza Carry↔Level8; la densita' overflow e' solo condizione di prefisso — work/components/Carry.lean
6. PROVED: Bound sharp Delta≤log((2^(k-S)+3)/4) e famiglia astratta infinita che confuta la contraddizione asintotica Baker-correzione — work/components/Countermodels.lean
7. PROVED: Il pacchetto a due campi implica Level 8 tramite Carry; PenultimateCollatzBridge↔Baker∧Level8, senza usare Baker come esclusione cicli — work/components/Architecture.lean
8. PROVED: Conversioni condizionali Matveev/Rhin e SharpCorrectionComparison esplicita sullo stesso testimone effettivo; fonti primarie e limiti documentati — work/components/BakerRhin.lean
9. PROVED: Adapter autonomi e costruzione dei cinque obblighi legacy dai due campi, con finite exclusion K0=19 e nessuna premessa Baker nascosta — work/Integration.txt
10. PROVED: Cutoff affine ottimale n≤572 per k≤19, con 10830 casi kernel effettivi, sharp witness 572 e fallimento del candidato 573 — work/components/FiniteKernel.lean
11. PROVED #1: Modulo Livello 7 autonomo verificato: sharp bounds, kernel k≤19, Carry e chiusura condizionata Level 8, con gap Baker e non-indipendenza espliciti, usando #2 #5 #6 #7 #8 #9 #10 — checks/11-proof.md
12. CHECK #11 [self]: PASS: lettura della copia pulita, algebra, quantificatori, tutti i casi, adapter e confini aperti; nessun gap trovato — checks/11-read.md
13. CHECK #11 [compute]: PASS: 15299 assertion indipendenti su 129 dati affini, 10830 orbite, 2176 prefissi bit, sharp bounds, famiglia e Carry — checks/11-compute.md
14. CHECK #11 [lean]: PASS: build diretta zero warning, Collatz 8713 job, completa 8725 job, 245/245 report standard e tipi confrontati — checks/11-lean.md
15. CHECK #11 [model]: PASS: tre audit integrati accettati dopo riesecuzione; corretto il parsing attributi e verificati 182/182 teoremi piu' cross-level — checks/11-model.md
