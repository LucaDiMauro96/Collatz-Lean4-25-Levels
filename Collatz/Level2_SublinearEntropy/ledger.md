1. OPEN [goal]: Modulo Korec Livello 2 completo, compilato e verificato in ZFC, con soglia beta>1/2 corretta — problem.md
2. PROVED: Ostruzione finita di Korec: beta(theta)*k<S+1 e beta(theta)>1/2 — work/components/FiniteObstruction.lean
- checkpoint after #2: progress
3. PROVED: Bound entropico esatto per ogni coefficiente binomiale, inclusi i bordi — work/components/EntropyBinomial.lean
4. PROVED: Conteggio esatto Nat.choose k j su ZMod e blocchi diadici, con code ceil — work/components/DyadicCounting.lean
- checkpoint after #4: progress
5. PROVED: Code binomiali normalizzate con gap entropyGap positivo e limiti a zero — work/components/EntropyTails.lean
6. PROVED: Decadimento esponenziale di Korec per badBlock e densita' uno di goodBlock — work/components/KorecChernoff.lean
- checkpoint after #6: progress
7. PROVED #1: Modulo Korec completo per #2 #3 #4 #5 #6: entropia, conteggio, Lyapunov, decadimento gamma(c) e operatori modali — CollatzSublinearEntropy.lean
8. CHECK #7 [model]: PASS: lettura di fedelta' degli enunciati, soglie, bordi, denominatori e variante per famiglie P_k; nessun gap — checks/7-read.md
9. CHECK #7 [compute]: PASS: ricomputazione finita di entropia, code, conteggi, Lyapunov e blocco cattivo con k0 effettivo, exit 0 — checks/7-compute.md
10. CHECK #7 [lean]: PASS: Lean e Lake exit 0, zero warning, 156/156 report assiomatici standard — checks/7-lean.md
