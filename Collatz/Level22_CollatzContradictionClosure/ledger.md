1. OPEN [goal]: Realizzazione verificata del Level 22 con dicotomia, eliminazioni condizionate, chiusura di Collatz sotto le due frontiere esplicite e certificati finiti non vacui — problem.md
2. OPEN: Verità aritmetica di FiniteSupportNonTrapping — problem.md
3. OPEN: Verità aritmetica di OscillatingNonCompensation — problem.md
4. PROVED: Dicotomia incondizionata del minimale fra ramo ribelle definitivo e ramo oscillante compensato — notes.md#6
5. PROVED: Eliminazione del ramo ribelle definitivo sotto FiniteSupportNonTrapping esplicito — notes.md#6
6. PROVED: Chiusura per assurdo e teorema di Collatz condizionato a entrambe le frontiere esplicite, con costruzione Nat.find — notes.md#6
7. PROVED [case]: Certificato kernel per ogni 1≤n≤4096, bound sharp 150 e conseguenze n*≥4097 e size≥13 — notes.md#5
8. PROVED [case]: Pacchetto finito non vacuo per k≤12 con cutoff 4,7,8 e ostruzione positiva per tutte le shell alte — notes.md#7
9. PROVED #1: Realizzazione verificata del Level 22 che integra #4, #5, #6, #7 e #8, lasciando aperte le due frontiere — CollatzContradictionClosure.lean
10. CHECK #9 [lean]: PASS: build diretta, lake env lean e lake build Collatz, 383/383 assiomi standard, 40/40 controlli e audit dei quantificatori — checks/9-lean.md
11. CHECK #9 [compute]: PASS: 4096 tempi ri-calcolati due volte, 78 tabelle Gauss, soglie sharp e audit integrato; nessuna consistenza globale inferita — checks/9-compute.md
12. CHECK #9 [model]: PASS: revisore indipendente m8 sulla clean proof e sul sorgente installato; nessun gap, entrambe le frontiere OPEN — checks/9-model.md
