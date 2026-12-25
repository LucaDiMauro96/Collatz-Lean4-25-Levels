1. OPEN [goal]: Modulo maestro Livello 8 autonomo con equivalenza standard/accelerata, master equivalences, chiusura condizionata e certificato gerarchico onesto — problem.md
2. PROVED: Equivalenza esatta AcceleratedCollatzConjecture↔StandardCollatzConjecture, con vista a due stati e anchor temporali verificati — work/components/StandardEquivalence.lean
3. PROVED: Master equivalences: Accelerated↔Carry, Accelerated↔GlobalOrbitBounded∧OnlyTrivialPositiveCycles e Accelerated↔BoxPointwise reaches-one — work/components/MasterEquivalences.lean
4. PROVED: Chiusura condizionata Accelerated∧Standard da EffectiveBaker+SharpCorrectionComparison sui cicli effettivi e LyapunovDescentHypothesis, senza input nascosti — work/components/DiophantineFrontier.lean
5. PROVED: Record DeltaZFC_Collatz_Hierarchy interamente istanziato con proof term dei livelli inclusi, testimone Coherent2AdicInt e sola chiusura condizionata della frontiera — work/components/Hierarchy.lean
6. RETRACT #4: La prima interfaccia usava StrictDescent diretto come LyapunovDescentHypothesis, piu' forte della definizione legacy con premessa di frequenza; sostituita dal pacchetto esatto rigidity+Lyapunov
7. PROVED: Chiusura condizionata corretta: EffectiveBakerTail+SharpCorrectionComparison residua S≠1 per i cicli e DiophantineFinitePrefixRigidity∧LyapunovDescentHypothesis legacy per la divergenza, con k≤19 e S=1 gia' dimostrati — work/components/FrontierAdapter.lean
8. PROVED #1: Architettura maestra Livello 8 verificata: equivalenze standard/master, chiusura legacy condizionata e record gerarchico con proof term, usando #2 #3 #5 #7 — checks/8-proof.md
9. CHECK #8 [self]: PASS: lettura della copia pulita, clock, algebra, quantificatori, legacy, record e confini aperti; nessun gap trovato — checks/8-read.md
10. CHECK #8 [compute]: PASS: 59687 assertion indipendenti su clock, coerenza, cassetto, periodi finiti, sharp e discesa — checks/8-compute.md
11. CHECK #8 [lean]: PASS: build diretta zero warning, Collatz 8714 job, completa 8726 job, 1878/1878 report standard e tipi confrontati — checks/8-lean.md
12. CHECK #8 [model]: PASS: otto audit finali accettati dopo riesecuzione; 1878 report pubblici, 3663 costanti e regressione TYPEHASH byte-identica — checks/8-model.md
