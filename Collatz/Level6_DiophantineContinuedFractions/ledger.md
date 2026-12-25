1. OPEN [goal]: Modulo Livello 6 autonomo con frazioni continue, piccoli periodi, riporti e ponte L6+L7→8, enunciati corretti e verificati — problem.md
2. PROVED: Esclusione di ogni ciclo accelerato positivo con n≥3 e ritorno 1≤k≤12, con classificazione n=1∨n=2 — notes.md#7
3. PROVED: Bound esatto C-dipendente e riduzione di Legendre con soglia 2kC<n3^S log3; bound numeratore-uno condizionato a C≤3^S — notes.md#8
4. PROVED: Contromodello: minimalita' non implica C≤3^S o Δ<1; la forma classica usa m/x_min e la soglia generale n>2mk/log3 — notes.md#9
5. PROVED: Audit primario: API Legendre e classica Δ<m/x_min; unit bound solo per m=1 o stima indipendente, con contromodello minimale compilato — notes.md#10
6. PROVED: Ponte onesto L6+L7→L8 con tre esclusioni complementari e due rami Lyapunov, senza riuso della vecchia esclusione completa — notes.md#11
7. PROVED: Bilancio esatto size(orbit)+k+N=size n+2S, bound e caratterizzazioni AllOddOverflow/NoOddOverflow — notes.md#12
8. PROVED: Prefisso CF e tutte le ridotte 0..10 certificate da bracket di potenze intere, con Real.exists_convs_eq_rat per il ponte generale — notes.md#13
9. PROVED: Bound di correzione ottimi con OddSuffix e rapporto chiuso rafforzato conservando 2^k/Λ — notes.md#14
10. PROVED: Audit indipendente: controesempi numerator-one, soglia power-only e distinzione dei casi residui — notes.md#15
11. PROVED #1: Modulo Livello 6 autonomo integrato e verificato: bound e Legendre corretti, CF certificate, piccoli periodi, riporti e ponte condizionato L6+L7→L8, usando #2 #3 #4 #5 #6 #7 #8 #9 #10 — checks/11-proof.md
12. CHECK #11 [self]: PASS: lettura della copia pulita, quantificatori, tutti i casi, soglie e confini condizionati; nessun gap trovato — checks/11-read.md
13. CHECK #11 [compute]: PASS: 59879 assertion indipendenti su piccoli periodi, 2176 bilanci, 8191 parole, CF, potenze e contromodelli — checks/11-compute.md
14. CHECK #11 [lean]: PASS: build diretta senza warning, Collatz 8712 job, completa 8724 job, 334/334 report standard piu' un privato e tipi confrontati — checks/11-lean.md
15. CHECK #11 [model]: PASS: quattro direzioni finali Ultramath accettate dopo riesecuzione; gap inductive dell'audit corretto e verificato 334/334 — checks/11-model.md
