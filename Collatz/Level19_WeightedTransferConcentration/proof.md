# Level 19 — Weighted Transfer and Concentration

**Status:** `REFUTED #12. The argument was checked by: lean, model.` La formulazione letterale congiunta contiene clausole false e una frontiera aperta. Il modulo corretto è realizzato e verificato: dimostra la generatrice binomiale, la massa pesata, Chernoff e il decadimento $39/40$, il rango uno per ogni $K$, la proiezione normalizzata, una contrazione globale supplementare e il ponte affine corretto. Non dimostra né assume Collatz.

Il gate è in `checks/siege-gate.log`; i 321 rapporti sugli assiomi sono in `VERIFICATION.md`.

## 1. Definizioni e preimmagini

Per $a(n)=n/2$ sui pari e $a(n)=(3n+1)/2$ sui dispari, ogni $r\in\mathrm{Fin}(2^K)$ ha due controimmagini in $\mathrm{Fin}(2^{K+1})$: $e_K(r)=2r$ e l'unica soluzione dispari di $3x+1\equiv2r\pmod{2^{K+1}}$. La seconda è costruita con il resto cinese e la coprimalità di 3 con $2^{K+1}$.

`preimage_iff` dimostra che le due soluzioni sono distinte ed esaustive. L'operatore usa i residui di queste controimmagini:

$$W\mu(r)=\frac12(\mu(e_K(r))+\lambda\mu(o_K(r))).$$

I residui degli input non vanno confusi con l'output $r$: già a $K=1$ vi sono controesempi espliciti. Sui vettori costanti $W$ agisce come moltiplicazione per $(1+\lambda)/2$.

## 2. Binomiale esatto

Sia $Z_k(\lambda)=\sum_{n\in\mathrm{Fin}(2^k)}\lambda^{S(n,k)}$. Le due controimmagini complete forniscono una biezione

$$\mathrm{Fin}(2^k)\times\mathrm{Bool}\simeq\mathrm{Fin}(2^{k+1}).$$

Se una classe $r$ ha conteggio $S$, la controimmagine pari ha lo stesso conteggio $S$; quella dispari ha conteggio $S+1$, perché il passo accelerato successivo ha ancora residuo $r$ modulo $2^k$. Quindi la coppia contribuisce

$$\lambda^S+\lambda^{S+1}=(1+\lambda)\lambda^S.$$

La biezione dà $Z_{k+1}=(1+\lambda)Z_k$. Il caso $k=0$ è una sola parola vuota e $Z_0=1$, anche per $\lambda=0$ o $\lambda=-1$. Per induzione:

$$Z_k(\lambda)=(1+\lambda)^k.$$

Questo è `sum_lambda_pow_cycleOdds`, valido per ogni $\lambda\in\mathbb Q$ senza ipotesi di positività.

## 3. Massa dopo $k$ iterazioni

Sia $M(\mu)=\sum_r\mu(r)$. La costante uno è autovettore di $W$ con autovalore $a=(1+\lambda)/2$; per linearità delle iterate,

$$W^k\mathbf1=a^k\mathbf1.$$

Poiché $M(\mathbf1)=2^K$,

$$M(W^k\mathbf1)=2^K a^k=2^{K-k}(1+\lambda)^k.$$

L'ultima uguaglianza usa soltanto algebra razionale e $k\le K$ per scrivere $(K-k)+k=K$. Applicando la binomiale si ottiene `weightedTransfer_iterate_one`:

$$M(W^k\mathbf1)=2^{K-k}\sum_{n\in\mathrm{Fin}(2^k)}\lambda^{S(n,k)}.$$

## 4. Conteggio ribelle e Chernoff

Sia $m_k=\min\{S:2^k\le3^S\}$, implementato con `Nat.find`. L'esistenza segue da $2^k\le3^k$, quindi la specifica dà anche $m_k\le k$ e minimalità su ogni testimone.

Sul filtro ribelle $2^k\le3^{S(n,k)}$ si ha $m_k\le S(n,k)$. Per $\lambda\ge1$, la monotonia delle potenze dà $\lambda^{m_k}\le\lambda^{S(n,k)}$. Sommando gli indicatori:

$$R_k\lambda^{m_k}\le\sum_{n\in\mathrm{Fin}(2^k)}\lambda^{S(n,k)}=(1+\lambda)^k.$$

Questo è `rebel_cylinder_count_bound`; vale anche a $k=0$.

Per il decadimento si usa soltanto $3^5<2^8$. Se $2^k\le3^s$ e fosse $8s<5k$, allora $(3^s)^5\le(2^k)^5$ combinato con $3^5<2^8$ produrrebbe $3^s<2^k$, contraddizione. Quindi $5k\le8s$.

Dalla stima $R\lambda^m\le(1+\lambda)^k$ si passa all'ottava potenza. Un coefficiente $c\ge0$ con certificato

$$(1+\lambda)^8\le c^8\,2^8\,\lambda^5$$

dà $R/2^k\le c^k$ dopo monotonia, cancellazione del fattore positivo $\lambda^{5k}$ e radice ottava. `norm_num` dimostra il certificato per $c=39/40$ sia a $\lambda=2$ sia a $\lambda=3/2$. Pertanto, per ogni $k$:

$$\frac{R_k}{2^k}\le(39/40)^k.$$

Non si afferma che questo sia il tasso ottimo. A $\lambda=1$ il certificato non è stretto; inoltre il rapporto $(1+\lambda)/\lambda^\theta$ senza il denominatore 2 della densità è maggiore di 1 per ogni $\lambda\ge1$, quindi non era una condizione di decadimento utilizzabile.

## 5. Dimezzamento del periodo

Un osservabile $\mu$ è `PeriodicMod K p μ` se $\mu(r)=\mu(s)$ ogni volta che $r\equiv s\pmod p$. Partendo dal periodo completo $2^K$, il trasferimento dimezza il periodo.

Infatti, se $r\equiv s\pmod{2^{j-1}}$, allora $2r\equiv2s\pmod{2^j}$, quindi le controimmagini pari sono congrue modulo $2^j$. Per quelle dispari, le congruenze $3x+1$ si riducono alla stessa relazione; la coprimalità di 3 permette di cancellarla. Passando ai residui modulo $2^K$ e usando la periodicità di $\mu$, i due valori del transfer coincidono. Questo è `periodicMod_weightedTransfer`.

Per induzione, dopo $j\le K$ passi il periodo è $2^{K-j}$. Al tempo $K$ il periodo è 1: tutte le righe di $W^K\mu$ coincidono.

## 6. Formula duale e collasso dei vettori base

Il peso di una preimmagine completa $n$ è

$$\operatorname{pathWeight}_{K,j,\lambda}(n)=\begin{cases}\frac12\lambda^{S(a(n),j)},&n\text{ pari},\\\frac\lambda2\lambda^{S(a(n),j)},&n\text{ dispari}.\end{cases}$$

La biezione delle due fibre trasforma la somma su $\mathrm{Fin}(2^{K+1})$ in quella del transfer. La seconda biezione, bit alto/residuo basso, la valuta come

$$\sum_x\mu(x)\lambda^{S(x,j+1)}.$$

Per induzione, per ogni $j\le K$:

$$M(W^j\mu)=\sum_x\mu(x)\lambda^{S(x,j)}.$$

Prendendo $\mu=\delta_x$, il membro destro è $\lambda^{S(x,K)}$. Al tempo $K$ tutte le $2^K$ righe sono uguali, quindi ogni riga vale la massa divisa per $2^K$:

$$W^K\delta_x(r)=2^{-K}\lambda^{S(x,K)}.$$

Questa è `weightedTransfer_basis_collapse`, dimostrata per ogni $K,\lambda$ senza `decide` e senza una premessa `hpow` residua.

## 7. Rango uno e autovalori

Sia $v_\lambda(x)=\lambda^{S(x,K)}$. La valutazione sui vettori base determina ogni colonna della matrice, quindi

$$W^K=2^{-K}\mathbf1\otimes v_\lambda.$$

Per la binomiale, $\sum_xv_\lambda(x)=(1+\lambda)^K$. Ne seguono gli autovettori destro e sinistro con autovalore

$$\frac1{2^K}\sum_xv_\lambda(x)=\left(\frac{1+\lambda}{2}\right)^K.$$

I quattro casi richiesti sono certificati da `weightedMatrix_four_threeHalves_eigen`, `weightedMatrix_four_two_eigen`, `weightedMatrix_six_threeHalves_eigen` e `weightedMatrix_six_two_eigen`: $625/256$, $81/16$, $15625/4096$, $729/64$.

## 8. Proiezione normalizzata e contrazione supplementare

Con $c=2/(1+\lambda)$, lo scalare attraversa le potenze matriciali:

$$(cW)^K=(1+\lambda)^{-K}\mathbf1\otimes v_\lambda=:P_\lambda.$$

Le righe di $P_\lambda$ sommano a 1 per la binomiale; per $\lambda>0$ sono nonnegative. $P_\lambda$ fissa $\mathbf1$, è idempotente e annulla esattamente $\{\mu:\sum_xv_\lambda(x)\mu(x)=0\}$.

Pertanto $P_\lambda$ **non** contrae strettamente tutto lo spazio: $\|P_\lambda\mathbf1\|=\|\mathbf1\|$. Inoltre $2/(1+\lambda)<1$ soltanto per $\lambda>1$. La contrazione corretta della proiezione è sul kernel pesato, non sul generico spazio a somma nulla.

Per la contrazione globale si introduce $C_\lambda=(1+\lambda)^{-1}W=P_\lambda/2$ al livello dell'operatore. Al tempo $K$:

$$C_\lambda^K=2^{-K}P_\lambda.$$

La nonespansività di $P_\lambda$ segue dalla disuguaglianza triangolare e dalle righe di probabilità:

$$\|P_\lambda\mu\|_\infty\le\|\mu\|_\infty.$$

Se $K>0$, allora $2^{-K}<1$; se $\mu\ne0$, $\|\mu\|_\infty>0$. Quindi `contractiveTransfer_K_norm_lt` dimostra

$$\|C_\lambda^K\mu\|_\infty<\|\mu\|_\infty.$$

Questa è una contrazione stretta globale al tempo $K$, distinta dalla semplice proiezione normalizzata.

## 9. Ponte affine e limiti

L'identità ricorsiva è $2^k x_k=3^S n+C$. Se $3^S\le2^k$, la sottrazione naturale non è ambigua e:

$$x_k<n\iff C<(2^k-3^S)n.$$

La versione intera vale senza il vincolo di segno usando $((2:\mathbb Z)^k-(3:\mathbb Z)^S)n$. Il ponte include anche il bound di non-discesa, criteri di discesa a tempo positivo e il fatto che i dati $S,C$ siano funzioni della classe di residuo per rigidità delle parole di parità.

Tre clausole troppo forti sono esplicitamente refutate da testimoni: nonincrease+correction_lt⇒rebel; correction≤gap⇒strict descent; absolute small-C⇒descent. A tempo zero ogni orbita è ribelle e nonincreasing, quindi il caso $k=0$ non può essere eliminato indiscriminatamente.

La riduzione globale dei sopravvissuti alle classi ribelli resta **OPEN**: una versione universale implicherebbe conclusioni sui cicli non banali che non seguono da questo modulo. Non viene introdotta alcuna ipotesi accessoria per presentarla come teorema.

## 10. Verifica

- Build diretta: PASS, zero errori/warning, 4,10 s.
- `lake build Collatz`: PASS, 8726 job, zero errori/warning, 6,95 s.
- Assiomi: 321/321 rapporti, soltanto `propext`, `Classical.choice`, `Quot.sound`; 3 dichiarazioni senza assiomi.
- Controlli pubblici: 41/41.
- Picco massimo: 7.165.771.776 byte; baseline 6.911.705.088 byte; overhead massimo 254.066.688 byte. I limiti 8,5 GB, 12 GB e 3 GB sono tutti soddisfatti.
- Audit esterni rieseguiti: orbita, API sparsa, binomiale, Chernoff, proiezione e ponte.
- Audit statico: `checks/static-audit.json` = PASS.

Non sono stati usati risultati bibliografici esterni: gli argomenti sono autocontenuti e verificati localmente con Lean 4.33.1/Mathlib. Non è stata effettuata una revisione umana indipendente. Nessuna affermazione globale di Collatz, nessuna esclusione generale dei cicli e nessun tasso ottimo viene rivendicato.
