# Level 18 — Transfer Operator

**Status:** `REFUTED #8. The argument was checked by: lean, model.` La formulazione letterale che pretendeva l'identità di `truncTransfer` e la refutazione del mixing è falsa. Il modulo corretto è stato realizzato e verificato: dimostra preimmagini, dualità, massa, positività, momento $k/2$, supporto finito e mixing esatto al tempo $K$ per $K=4,6$. Non dimostra né assume la congettura di Collatz.

Il gate completo è in `checks/siege-gate.log`; la tabella dei 212 rapporti sugli assiomi è in `VERIFICATION.md`.

## 1. Passo accelerato e due controimmagini

Per $n\in\mathbb N$ il passo è

$$a(n)=\begin{cases}n/2,&n\text{ pari},\\(3n+1)/2,&n\text{ dispari}.\end{cases}$$

Se $n\equiv m\pmod{2M}$, la parità coincide. Nel caso pari si cancella 2 direttamente; nel caso dispari si ottiene una congruenza per $3n+1$ e $3m+1$, poi si divide per 2. Quindi

$$a(n)\equiv a(m)\pmod M.$$

Con $M=2^K$ segue `acceleratedStep_mod_of_modEq`: il residuo dopo un passo dipende soltanto dal residuo iniziale modulo $2^{K+1}$.

Per $r<2^K$, la controimmagine pari è $e_K(r)=2r$ in `Fin (2^(K+1))`. Quella dispari è l'unica soluzione di

$$3x+1\equiv2r\pmod{2^{K+1}},$$

costruita con `Nat.chineseRemainder`; 3 è coprimo con $2^{K+1}$. La coprimalità dà anche unicità. Le prove `preimage_unique_of_even` e `preimage_unique_of_odd` risalgono dalla congruenza dell'output e dalla parità comune alla congruenza degli input modulo $2^{K+1}$. Per rappresentanti canonici limitati, questa è uguaglianza. `preimage_iff` afferma quindi che ogni fibra contiene esattamente le due soluzioni distinte, una pari e una dispari.

## 2. Koopman, transfer e dualità

Sia $q_K(x)=a(x)\bmod2^K$. Il Koopman è $K_Kf=f\circ q_K$ e il transfer è

$$T_K\rho(r)=\frac12(\rho(e_K(r))+\rho(o_K(r))).$$

La funzione `twoPreimagePair` enumera gli input come $(r,\mathrm{false})\mapsto e_K(r)$ e $(r,\mathrm{true})\mapsto o_K(r)$. Completezza, distinzione e il fatto $q_K(e_K(r))=q_K(o_K(r))=r$ la rendono biiettiva. Il cambio di variabile nella somma finita dà

$$\sum_x K_Kf(x)\rho(x)=\sum_r f(r)(\rho(e_K(r))+\rho(o_K(r)))=2\sum_r f(r)T_K\rho(r),$$

che è `koopman_transfer_duality`.

Poiché $q_K$ riporta entrambe le controimmagini a $r$, `transferOp_koopmanOp` è l'identità. La densità costante 1 è invariante perché il transfer ne calcola la media su due valori.

## 3. Estensione periodica: perché l'identità è falsa

L'estensione è $P_K\mu(x)=\mu(x\bmod2^K)$, senza avanzare l'input. Il troncamento studiato è $S_K=T_KP_K$, cioè

$$S_K\mu(r)=\frac12\left(\mu(e_K(r)\bmod2^K)+\mu(o_K(r)\bmod2^K)\right).$$

Le due controimmagini hanno output accelerato $r$, ma i loro residui **prima** del passo non sono in generale $r$. Già $e_K(r)=2r$ mostra che la premessa necessaria alla vecchia dimostrazione dell'identità è falsa.

Per $K=1$, sulla massa puntiforme in 0 il valore in 0 è $1/2$, non 1: `truncTransfer_one_delta_at_zero` e `truncTransfer_one_ne_id` lo formalizzano. Non viene esportato alcun adattatore basato sulla premessa falsa.

## 4. Massa e positività

Gli elementi di `Fin (2^(K+1))` si parametrizzano come $(q,r)\in\mathrm{Fin}\,2\times\mathrm{Fin}(2^K)$ con valore $r+2^Kq$. Su ciascuna fibra di questa equivalenza $P_K\mu$ vale $\mu(r)$, quindi

$$M(P_K\mu)=2M(\mu),\qquad M(\mu):=\sum_r\mu(r).$$

Ponendo $f=1$ nella dualità si ottiene $M(T_K\rho)=M(\rho)/2$. Di conseguenza `mass_truncTransfer` dimostra $M(S_K\mu)=M(\mu)$.

Ogni valore di $S_K\mu$ è metà della somma di due valori di $\mu$; questo dimostra conservazione di nonnegatività e positività stretta. La media triangolare dà anche nonespansività nella norma sup.

## 5. Certificato di mixing

La matrice naturale $N_K$ è definita da

$$N_K(r,x)=\mathbf 1_{e_K(r)\bmod2^K=x}+\mathbf 1_{o_K(r)\bmod2^K=x}.$$

Il suo operatore sparso su $v:\mathrm{Fin}(2^K)\to\mathbb N$ è

$$(\mathcal N_Kv)(r)=v(e_K(r)\bmod2^K)+v(o_K(r)\bmod2^K).$$

`natTruncTransfer_eq_mulVec` identifica questa azione con $N_Kv$; per induzione, `natTruncTransfer_iterate` identifica $\mathcal N_K^m v$ con $N_K^m v$.

### Base e potenza naturale

Per $K=4$, un certificato ordinario `decide` sui 16 vettori base dimostra

$$\mathcal N_4^4(\mathbf 1_x)=\mathbf 1\quad\text{per ogni }x.$$

Per $K=6$, lo stesso fatto è diviso in 64 dichiarazioni, una per stato di arrivo. Ogni riga quantifica sui 64 vettori base e usa solo calcoli naturali chiusi. Le 64 righe si ricompongono in $\mathcal N_6^6(\mathbf 1_x)=\mathbf 1$.

La valutazione su $\mathbf 1_x$ è la colonna $x$ della matrice. Quindi `Matrix.ext_of_mulVec_single` dà

$$N_4^4=J_4,\qquad N_6^6=J_6,$$

dove ogni coefficiente di $J_K$ è 1. Questa suddivisione evita sia l'espansione densa $64^5$ sia un unico grande termine di prova.

### Cast ai razionali

`truncMatrix_eq_smul_ratNat` dimostra $S_K=N_K/2$ dopo `Nat.castRingHom ℚ`. Per matrici quadrate razionali, `matrix_smul_pow` dà $(cN)^m=c^mN^m$ usando `Matrix.smul_mul` e `Matrix.mul_smul`; `Matrix.map_pow` commuta il cast con le potenze. Pertanto

$$S_K^K=2^{-K}N_K^K=2^{-K}J_K,$$

che sono `truncMatrix_pow_four` e `truncMatrix_pow_six`.

Poiché $(2^{-K}J_K)\mu=M(\mu)u_K$, con $u_K(r)=2^{-K}$, si ottiene

$$S_K^K\mu=M(\mu)u_K.$$

Se $S_K\mu=\mu$, tutte le iterate sono uguali a $\mu$ e dunque $\mu=M(\mu)u_K$. Se $M(\mu)=0$, la $K$-esima iterata è il vettore nullo.

### Il tempo $K-1$ non basta

Per $K=4,6$, partendo dalla massa puntiforme in 2, il valore nello stato 2 dopo rispettivamente 3 e 5 passi è 0. La proiezione uniforme assegnerebbe invece $1/16$ e $1/64$. Quindi

$$S_4^3\ne2^{-4}J_4,\qquad S_6^5\ne2^{-6}J_6.$$

Il primo tempo di mixing è dunque esattamente $K$ nei due casi certificati.

## 6. Non-contrazione al primo passo

Il vettore `fourSign` ha valore +1 in 1,4 e −1 in 3,10, zero altrove. Ha massa 0, è non nullo e ha norma sup 1. Allo stato 2 il trasferito vale 1; insieme alla nonespansività questo mostra che anche l'immagine ha norma sup 1. Perciò nessun fattore uniforme $c<1$ può contrarre questo vettore al primo passo, sia per $K=4$ sia per $K=6$.

Non vi è contraddizione: la contrazione immediata non è il meccanismo dimostrato; il meccanismo è l'annullamento esatto delle componenti a massa nulla al tempo $K$.

## 7. Valore atteso dei passi dispari

Si accoppiano $n$ e $2^k+n$. La congruenza modulo $2^k$ implica che i primi $k$ dati affini e le parità intermedie coincidano. L'identità affine esatta dà inoltre

$$a^{[k]}(2^k+n)=a^{[k]}(n)+3^{S(n,k)},$$

dove $S(n,k)$ è il numero di input dispari. Poiché $3^{S(n,k)}$ è dispari, esattamente uno dei due input al tempo $k$ è dispari. Ogni coppia contribuisce quindi $2S(n,k)+1$ passi dispari su $k+1$ tempi.

La ricorrenza sul totale è

$$E_{k+1}=2E_k+2^k,\qquad E_0=0,$$

da cui $2E_k=k2^k$. Dopo il cast a $\mathbb Q$ e la divisione per $2^k$:

$$\frac1{2^k}\sum_{n:\mathrm{Fin}(2^k)}S(n,k)=\frac k2.$$

Il caso $k=0$ è incluso.

## 8. Supporto finito

Se $0<n$ e `Nat.size n ≤ K`, allora $n<2^K$ per `Nat.size_le.mp`. Il rappresentante è quindi letteralmente $\langle n,\cdot\rangle:\mathrm{Fin}(2^K)$. Per ogni $i\ge\mathrm{Nat.size}(n)$ si ha $n<2^i$ e il bit $i$ è nullo; in particolare ciò vale negli indici richiesti sotto $K$. Due rappresentanti con lo stesso valore sono uguali per `Fin.ext`. `finiteSupport_eq_residue` identifica questa costruzione con il residuo canonico.

## 9. Verifica e limiti

- Build diretta: PASS, zero errori/warning, 78,93 s.
- `lake build Collatz`: PASS, 8725 job, zero errori/warning, 79,92 s.
- Assiomi: 212/212 rapporti; soltanto `propext`, `Classical.choice`, `Quot.sound`, con 2 dichiarazioni prive di assiomi.
- Controlli pubblici: 31/31.
- Massimo RSS: 7.770.009.600 byte; baseline 6.911.750.144 byte; overhead massimo 858.259.456 byte. I limiti 8,5 GB e 1,5 GB sono soddisfatti.
- Audit esterno: due implementazioni G, H, C e il ricalcolo matriciale del coordinatore, tutti rieseguiti PASS.
- Audit statico: `checks/static-audit.json` = PASS.

In Lean il mixing è dimostrato per $K=4,6$; gli altri casi $K\le6$ restano soltanto controlli esterni. Non viene affermata una formula Lean per ogni $K$, una contrazione al primo passo, un drift globale, l'esclusione dei cicli o Collatz. Non sono stati usati risultati bibliografici esterni: l'argomento è autocontenuto e verificato localmente contro Lean 4.33.1/Mathlib. Non è stata effettuata una revisione umana indipendente.
