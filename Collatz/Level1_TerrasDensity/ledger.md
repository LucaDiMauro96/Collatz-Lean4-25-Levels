1. OPEN [goal]: Modulo Collatz Livello 1 completo e verificato in ZFC, con correzioni esplicite agli enunciati falsi del brief — problem.md
2. PROVED: Base dinamica Collatz: 47 teoremi compilati e assiomi standard — work/components/Base.lean
3. PROVED: Biiezione dei prefissi di parità con residui modulo 2^k e legge uniforme finita — work/components/Prefix.lean
4. PROVED: Frequenze dei cicli e limitatezza condizionata alla discesa — work/components/Cycle.lean
5. PROVED: Audit formale per #1: soglia 1/2<theta, frequenza accelerata 1/2 e limiti della stima ingenua — work/components/Audit.lean
- checkpoint after #5: progress
6. PROVED: Teorema di densita' di Terras nella forma finita richiesta, per #2 #3 — work/components/Density.lean
- checkpoint after #6: progress
7. CHECK #6 [model]: PASS: lettura completa di enunciato, casi pari/dispari, quantificatori, misura e normalizzazione; nessun gap — checks/6-read.md
8. CHECK #6 [compute]: PASS: costante e biiezione/implacazione finite ricomputate per N=1..8, exit 0 — checks/6-compute.md
9. CHECK #6 [lean]: PASS: build Lean e Lake, enunciato esatto e assiomi standard per terras_density e tutte le 159 dichiarazioni — checks/6-lean.md
10. TRIED #1: La via logaritmica ingenua chiude densita' e coefficiente, ma non la discesa puntuale alla soglia theta: termine affine non controllato; mantenere il goal aperto — notes.md#10
