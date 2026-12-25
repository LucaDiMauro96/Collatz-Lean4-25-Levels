# Level 18 — Transfer Operator

## Stato

`CollatzTransferOperator.lean` è installato e verificato con solo `import Mathlib`, zero errori/warning e i soli assiomi standard `propext`, `Classical.choice`, `Quot.sound` su **212/212 dichiarazioni**.

Il risultato non è l'identità dell'operatore periodico: quella formulazione è **refutata**. Il contenuto corretto è il **mixing finito esatto al tempo $K$** per $K=4,6$, insieme a massa, positività, dualità, primo momento $k/2$ e supporto finito.

## Operatore concreto

Per ogni stato $r$ vi sono due controimmagini al livello successivo: `evenPreimage K r = 2*r` e `oddPreimage K r`, ottenuta dalla congruenza $3x+1\equiv2r\pmod{2^{K+1}}$. Dopo estensione periodica:

$$T_K\mu(r)=\frac12\left(\mu(e_K(r)\bmod2^K)+\mu(o_K(r)\bmod2^K)\right).$$

Poiché in generale $2r\not\equiv r\pmod{2^K}$, `truncTransfer` non è l'identità. `transferOp_koopmanOp` è invece l'identità valida, distinta dall'estensione periodica.

## Risultati principali

- **Preimmagini:** completezza, esistenza e unicità per parità, limiti e coerenza del passo accelerato.
- **Dualità:** $\sum_x K f(x)\rho(x)=2\sum_r f(r)T\rho(r)$; invarianza della densità costante 1.
- **Massa:** estensione periodica raddoppia la massa, transfer la dimezza, il loro composto la conserva. Nonnegatività e positività stretta sono preservate.
- **Mixing:** $T_K^K=2^{-K}J$ e $T_K^{K-1}\ne2^{-K}J$ per $K=4,6$. Quindi ogni $\mu$ converge in esattamente $K$ iterazioni a `mass μ • uniformProb K`; uno stato stazionario ha necessariamente questa forma e i vettori a massa nulla sono annullati al tempo $K$.
- **Nessuna contrazione immediata:** per $K=4,6$ un testimone non nullo a massa nulla conserva norma sup 1 al primo passo. Questo è compatibile con il mixing successivo.
- **Momento:** la media uniforme di `cycleOdds` su `Fin (2^k)` è $k/2$ in $\mathbb Q$.
- **Supporto:** per $n>0$ e `Nat.size n ≤ K`, esiste un unico rappresentante canonico in `Fin (2^K)` con i bit richiesti nulli.

## Come è certificato il mixing

La matrice naturale conta le due controimmagini. L'iterazione sparsa evita sia l'esplosione delle potenze dense sia il blocco di `decide` sui razionali. I certificati sui vettori base danno $N_K^K=J$; cast e riscalamento producono $T_K^K=2^{-K}J$. Per $K=6$ le 64 righe sono dimostrate in dichiarazioni separate per contenere il picco di memoria.

Non vengono usati `sorry`, `admit`, `native_decide`, `opaque`, assiomi custom o bypass del kernel.

## Verifica

- Build diretta: PASS, 78,93 s.
- `lake build Collatz`: PASS, **8725 job**, 79,92 s.
- Assiomi: **212/212** rapporti standard; 2 dichiarazioni non dipendono da alcun assioma.
- Controlli pubblici: **31/31** in `checks/KeyStatements.lean`.
- Baseline Mathlib: 6.911.750.144 byte.
- Massimo picco: **7.770.009.600 byte**; massimo overhead: **858.259.456 byte**. Entrambi i limiti richiesti sono soddisfatti.
- Audit statico: `checks/static-audit.json` = PASS.
- Dettagli e tabella completa: `VERIFICATION.md`.
- Stato matematico e gate Siege: `proof.md` e `checks/siege-gate.log`.
- Manifest: `checks/SHA256SUMS`.

In Lean il mixing è dimostrato per $K=4,6$; gli altri casi $K\le6$ sono coperti soltanto dagli audit esterni. Non viene affermata una dimostrazione di Collatz né un risultato globale su drift o cicli.
