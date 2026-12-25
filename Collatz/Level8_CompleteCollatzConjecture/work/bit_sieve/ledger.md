1. OPEN [goal]: Modulo BitRunSieve autonomo con formula delle catene dispari, crivello modulo 4, certificati finiti n<4096 e equivalenza Windowed↔Carry — problem.md
2. OPEN: Correggere il brief W=60: n=27 non ha discesa entro 60, prima a 65; usare W=88 valido per tutto n<4096, mantenendo il controesempio documentato — notes.md#6
3. PROVED: Controesempio kernel: W=60 e' falso per n=27 (prima discesa a 65); n=2223 scende da 12 a 11 a k=88 dopo nessuna discesa a 87 — components/WindowCounterexample.lean
4. PROVED #2 [case]: Correzione #3 integrata nei certificati finiti: discesa Nat.size entro 88 per 3≤n<4096 e arrivo a 1 entro 150 per 1≤n<4096, tramite 16 blocchi da 256 — components/Assembly.lean
5. CHECK #4 [lean]: PASS: Assembly.lean compila con warningAsError, zero diagnostica; entrambi i teoremi usano solo propext, Classical.choice, Quot.sound — ../../checks/bit_sieve/assembly.log
6. PROVED #1: Modulo BitRunSieve autonomo: catene dispari e bound Nat.size, crivello modulo 4 corretto, certificati kernel finiti con W=88 e arrivo entro 150, equivalenza condizionale Windowed↔Carry e controesempi espliciti; nessuna asserzione globale di Collatz — ../../CollatzBitRunSieve.lean
7. CHECK #6 [lean]: PASS: compilazione diretta warningAsError, lake build Collatz 8715 job, lake build 8727 job, audit completo 141/141 con soli propext, Classical.choice, Quot.sound — checks/6-lean.md
8. CHECK #6 [compute]: PASS: ricomputazione indipendente di tutti i 4093 casi discesa e 4095 arrivo, massimi 88/150, formule odd-prefix e modulo 4, frontiere e controesempio 27/60 — checks/6-compute.md
9. CHECK #6 [model]: PASS: lettura model del candidato m8 e audit avversario indipendente m5; quantificatori, casi, indici, ipotesi e limiti di scope controllati, nessun gap — checks/6-model.md
