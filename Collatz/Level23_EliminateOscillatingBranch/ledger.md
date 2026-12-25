1. OPEN [goal]: Realizzazione verificata del Level 23 con formula di Eulero, code pari, riduzione oscillante, certificati finiti e motore ciclotomico — problem.md
2. OPEN: Verità aritmetica di FiniteSupportNonTrapping — problem.md
3. OPEN: Verità aritmetica di NoCompensatedDropWindow — problem.md
4. OPEN: Verità aritmetica di OscillatingNonCompensation — problem.md
5. PROVED: Formula di Eulero, cap geometrici, last-step dispari e congelamento su code pari — notes.md#8
6. PROVED: Non-discesa esatta del minimale su code pari con numeratore congelato — notes.md#8
7. PROVED: NoCompensatedDropWindow implica ONC e Collatz è chiuso sotto FSNT e NoCompWindow, senza abitare le frontiere — notes.md#9
8. PROVED [case]: Certificato di finestra stretta k≤150 per tutti 3≤n≤4096 riutilizzando i 16 blocchi fuel — notes.md#9
9. PROVED [case]: Soglia critica esatta e 13 coppie di massimi non ribelli fino a k=12, con boolWords complete e bound semantici — notes.md#10
10. PROVED: Motore ciclotomico per potenze di 3 modulo 2^k e aggiornamento cronologico wordCorrection — notes.md#11
11. PROVED #1: Realizzazione verificata del Level 23 che integra #5, #6, #7, #8, #9 e #10, lasciando le frontiere aperte — CollatzEliminateOscillating.lean
12. CHECK #11 [lean]: PASS: build diretta, lake env lean e lake build Collatz, 450/450 assiomi standard, 50/50 controlli e audit degli enunciati — checks/11-lean.md
13. CHECK #11 [compute]: PASS: formula di Eulero, code pari, soglie critiche, 13 massimi congiunti e lifting ciclotomico ri-calcolati; frontiere ancora OPEN — checks/11-compute.md
14. CHECK #11 [model]: PASS: audit indipendente m8 sul prefisso e le 67 nuove dichiarazioni; nessun gap, massimi non ribelli e frontiere OPEN — checks/11-model.md
