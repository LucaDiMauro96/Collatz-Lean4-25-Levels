# Level 20 — Finite Support Truncation

**Status:** `PROVED #10. The argument was checked by: lean, model.` Il modulo dimostra supporto e anelli, cattura quasi-ribelle, tutte le 78 intersezioni richieste e la decomposizione, oltre alla costruzione condizionata del controesempio minimale. Non dimostra né assume Collatz.

Il gate è in `checks/siege-gate.log`; la tabella completa degli assiomi è in `VERIFICATION.md`.

## 1. Supporto e anelli

`FiniteSupportSet L k` è il filtro $x.val<2^L$ su $\mathrm{Fin}(2^k)$. La mappa iniettiva dai valori minori di $2^L$ dà cardinalità esatta $2^L$ per $L\le k$. Inoltre $x.val<2^L$ equivale all'annullamento di tutti i bit da $L$ in poi; la versione limitata agli indici sotto $k$ è sufficiente grazie a `x.isLt`.

L'anello `FiniteSupportShell L k` richiede $2^{L-1}\le x.val<2^L$. È la differenza tra due supporti consecutivi, quindi per $L\ge1$ e $L\le k$ ha cardinalità $2^L-2^{L-1}=2^{L-1}$. A $L=0$ i due bound sono entrambi 1 e l'anello è vuoto.

Se `Nat.size n = L≥1`, le proprietà di `Nat.size` danno $2^{L-1}\le n<2^L$. Con $L\le k$ si ha $n<2^k$, quindi la proiezione canonica conserva il valore $n$ e appartiene all'anello. Per un residuo non nullo, l'indice `Nat.size x.val` determina univocamente il suo anello; anelli distinti sono disgiunti.

## 2. Cattura quasi-ribelle

La ricorsione definisce `cycleOdds` e `cycleCorrection` in modo che

$$2^kT^k(n)=3^S n+C,\qquad S=cycleOdds(n,k),\quad C=cycleCorrection(n,k).$$

Il cap è

$$C\le(3^S-2^S)2^{k-S}.$$

Sia $a=2^{L-1}$. Se $3^S\le2^k$, endpoint $n\le T^k(n)$ dà $(2^k-3^S)n\le C$. Poiché il coefficiente è nonnegativo, $a\le n$ implica $(2^k-3^S)a\le C$. Usando il cap e riordinando si ottiene

$$2^ka\le3^Sa+(3^S-2^S)2^{k-S}.$$

Se invece $2^k<3^S$, lo stesso enunciato segue da $2^ka\le3^Sa$ e dalla nonnegatività del cap. Il caso `Nat.size n = L≥2` fornisce $a\le n$; `k≥L` non è necessario per la disuguaglianza numerica, ma è usato per ottenere `residue n k).val = n` e quindi l'appartenenza all'anello.

`QuasiRebelSet L k` è il filtro definito da questa stessa disuguaglianza. Non implica `RebelSet`: il teorema `quasiRebel_not_rebel_example` conserva un controesempio concreto. Non si deduce alcun decadimento o esclusione di cicli.

## 3. Le 78 intersezioni

L'obiettivo è calcolare $\#(\mathrm{Shell}_{L,k}\cap\mathrm{RebelSet}_k)$ per $1\le L\le k\le12$. La valutazione monolitica di `Fin 4096` non rispetta il budget, quindi si usa un contatore sui naturali:

$$\operatorname{shellRebelNatCount}(L,k)=
\operatorname{countP}_{x\in[2^{L-1},2^L)}\bigl(2^k\le3^{S(x,k)}\bigr).$$

### Equivalenza semantica

Sia $\ell$ la lista `range'` dell'anello. È priva di duplicati, e `List.Nodup.card_eq_countP` identifica il cardinale del filtro di $\ell$ con `countP`.

Per confrontare quel filtro con `Shell ∩ RebelSet`, si usa `Finset.card_bij` con $a\mapsto\langle a,\cdot\rangle$ in `Fin (2^k)`:

- i bound di `List.range'` danno $2^{L-1}\le a<2^L$, quindi il rappresentante appartiene all'anello e, se è nel filtro, anche a RebelSet;
- `Fin.ext` dà iniettività;
- ogni elemento dell'intersezione è raggiunto dal proprio valore naturale.

Questo dimostra `shellRebel_inter_card_eq_natCount` una sola volta per tutte $L,k$ con $1\le L\le k$.

Dopo questa equivalenza, 78 valutazioni `decide` ordinarie calcolano i valori `shellRebelNatCount` e vengono trasferite alle intersezioni. Le 30 coppie vuote sono incluse esplicitamente. Non viene usato `native_decide`.

## 4. Decomposizione per anelli

Lo zero ha `cycleOdds 0 k = 0`, quindi è ribelle esattamente quando $2^k\le1$. Per $k\ge1$, $2^k>1$ e zero non è ribelle.

Gli anelli positivi sono disgiunti e coprono precisamente i residui non nulli. Un lemma generale su unioni finite disgiunte filtra ogni copertura e ne decompone il cardinale. La separazione del punto zero e la somma su `Icc 1 k` danno

$$R_k=(\text{if }2^k\le1\text{ then }1\text{ else }0)+
\sum_{L\in[1,k]}\#(\mathrm{Shell}_{L,k}\cap\mathrm{RebelSet}_k).$$

A $k=0$, la somma è vuota e il risultato è 1. La versione per $k\ge1$ omette il termine zero. I totali $1,1,1,4,5,6,22,29,37,130,176,562,794$ sono confermati esternamente da questa identità e dagli 78 certificati; non vengono aggiunti wrapper opzionali che aumenterebbero il picco di elaborazione.

## 5. Controesempio minimale

`NonreachingFromThree n` significa $3\le n\land NeverReachesOne(n)$, dove `NeverReachesOne` è la negazione di $\exists k,T^k(n)=1$. Sotto l'ipotesi che tale insieme sia non vuoto, `Nat.find` sceglie `n*`.

Se $T^k(n*)<n*$, due casi:

1. se l'endpoint è almeno 3, `neverReachesOne_tail` lo rende un testimone più piccolo, contro la definizione di `Nat.find`;
2. altrimenti l'endpoint è 1 o 2 per positività dell'orbita. Il primo è già arrivo a 1, il secondo arriva a 1 con un altro passo, contro `NeverReachesOne n*`.

Quindi $n*\le T^k(n*)$ per ogni $k$. Per ogni $m\ge3$ sotto $n*$, la minimalità dà `ReachesOne m`; poiché $m\ne1$, il tempo è positivo e $1<m$ fornisce la discesa richiesta. Ne segue `IsMinimalCounterexample n*` e anche `NeverReachesOne n*`.

Infine $n*\ge3$ dà $L=Nat.size(n*)\ge2$. Per $k\ge L$, non-discesa e supporto danno `residue n* k ∈ Shell ∩ QuasiRebelSet`. Se inoltre $2^k\le3^{S(n*,k)}$, la definizione di RebelSet dà `Shell ∩ RebelSet`. L'esistenza resta condizionata al testimone iniziale: non è affermata incondizionatamente né viene dimostrata una contraddizione globale.

## 6. Verifica e limiti

- Build diretta: PASS, zero errori/warning, 23,77 s.
- `lake build Collatz`: PASS, 8727 job, zero errori/warning, 27,41 s.
- Assiomi: 286/286 rapporti con soltanto `propext`, `Classical.choice`, `Quot.sound`.
- Controlli pubblici: 25/25.
- Intersezioni certificate: 78/78; vuote: 30/30.
- Picco massimo: 8.641.265.664 byte; baseline 6.912.401.408 byte; overhead massimo 1.728.864.256 byte. Il limite 12 GB è rispettato.
- Audit statico: `checks/static-audit.json` = PASS.
- Manifest deterministico: `checks/SHA256SUMS`.

Il calcolo è certificato soltanto per $k\le12$ e non viene estrapolato. `QuasiRebelSet` non implica `RebelSet`, la disuguaglianza non dà decadimento e il controesempio minimale esiste solo sotto l'ipotesi `NeverReachesOne`. Non sono stati usati risultati bibliografici esterni; nessuna revisione umana indipendente è stata effettuata.
