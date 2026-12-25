1. OPEN [goal]: Realizzazione verificata del Level 19: generatrice binomiale, massa pesata, bound ribelli e decadimento, rango uno e contrazione normalizzata, ponte affine di non-discesa e release ZFC — problem.md
2. REFUTED [case]: La sola normalizzazione 2/(1+λ) rende la K-potenza una proiezione idempotente rango uno con autovalore 1, quindi non può contrarre strettamente tutto lo spazio in alcuna norma; il fattore è <1 solo per λ>1 — notes.md#6
3. CHECK #2 [self]: PASS: per B≠0 e B²=B ogni vettore non nullo dell'immagine è fisso, quindi ‖Bx‖=‖x‖ e nessun q<1 è globale; per λ>1, 2<1+λ — notes.md#6
4. PROVED: Generatrice binomiale e massa pesata: per ogni λ∈ℚ e k, la somma dei pesi su Fin(2^k) è (1+λ)^k; per k≤K vale weightedTransfer_iterate_one — CollatzWeightedTransfer.lean
5. CHECK #4 [lean]: PASS: alias e teoremi A inclusi nella build canonica diretta e Lake, zero warning — checks/key-statements.log
6. PROVED: Chernoff su RebelCount per λ≥1 e decadimento uniforme della densità ≤(39/40)^k per λ=2 e λ=3/2, con k=0 incluso — CollatzWeightedTransfer.lean
7. CHECK #6 [lean]: PASS: threshold Nat.find, dominanza puntuale e certificati ottava potenza compilati nella build canonica — checks/key-statements.log
8. PROVED: Per ogni K e λ, collasso sparso e potenza K-esima rango uno con autovalore ((1+λ)/2)^K; normalizzazione a proiezione e fattore supplementare strettamente contrattivo in norma sup per K>0 e λ>0 — CollatzWeightedTransfer.lean
9. CHECK #8 [lean]: PASS: collasso generale senza decide, quattro autovalori, proiezioni e contractiveTransfer_K_norm_lt compilati e importati — checks/key-statements.log
10. PROVED: Ponte affine/residuo con rigidità delle parole: equivalenza esatta orbit<n ↔ C<(2^k-3^S)n sotto 3^S≤2^k e criteri di discesa espliciti, senza affermare la misura globale dei sopravvissuti — CollatzWeightedTransfer.lean
11. CHECK #10 [lean]: PASS: ponte affine, residui e tutti i controesempi compilati nella release canonica — checks/key-statements.log
12. REFUTED #1: L'obiettivo letterale congiunto è refutato: da #2 la proiezione 2/(1+λ)-normalizzata non è una contrazione globale; il rapporto Chernoff senza denominatore 2 è errato e la riduzione globale dei sopravvissuti resta aperta. La release corretta contiene invece #4, #6, #8 e #10 — CollatzWeightedTransfer.lean
13. CHECK #12 [lean]: PASS: build diretta e Lake, 321 rapporti standard, 41 controlli pubblici e audit statico; proiezione non contrattiva e contrazione supplementare distinte — checks/12-lean.md
14. CHECK #12 [compute]: PASS: sette audit esterni rieseguiti e controllo deterministico di release, inclusi controesempi, tasso 39/40 e risorse — checks/12-compute.md
15. CHECK #12 [model]: PASS: audit indipendente dello swarm su componenti e scope; collasso C verificato dal coordinatore dopo riparazione, nessuna affermazione Collatz globale — checks/12-model.md
