# Level 24 — Cyclotomic Gauss–Euler Assault

**Status:** `PROVED #11. The argument was checked by: lean, model.` La chiusura di Collatz è condizionata a `FiniteSupportNonTrapping` e `NoCompensatedDropWindow`, che restano OPEN. Le leggi uniformi, l’ordine massimo, le leggi snoc, la fuga all-true, la fascia e i certificati sono dimostrati; non viene presentata una prova incondizionata della congettura.

Il gate è in `checks/siege-gate.log`; la tabella completa degli assiomi è in `VERIFICATION.md`. Non sono stati usati risultati bibliografici esterni e nessuna revisione umana indipendente è stata effettuata.


## Enunciato

Il modulo autonomo dimostra in ZFC/Mathlib:

1. per ogni $k\ge4$, $3^{2^{k-3}}\equiv1+2^{k-1}\pmod{2^k}$ e la potenza non è 1; il caso $k=3$ è un controesempio esplicito alla formula originaria;
2. per ogni $k\ge3$, l'ordine massimo è $2^{k-2}$ e le potenze $3^j$ con $0\le j<2^{k-2}$ sono distinte modulo $2^k$;
3. le leggi uniformi del residuo di Gauss per `snoc_false`, la congruenza per `snoc_true` e la stazionarietà `snoc_true` esattamente su input dispari;
4. $R(\mathrm{replicate}(k,\mathrm{true}))=2^k-1$ e l'impossibilità di tale parola per `Nat.size n = L` con $k\ge L+1$;
5. il criterio uniforme di Eulero, la fascia di compensazione e la versione per code pari;
6. il teorema maestro condizionato `FiniteSupportNonTrapping → NoCompensatedDropWindow → ∀ n ≥ 1, ReachesOne n`.

Le due premesse asintotiche restano OPEN. Non viene affermata una dimostrazione incondizionata di Collatz.

## 1. Ordine massimo

Il passo critico usa $x=a^e$, $b=1+2^{k-1}$ e $t=2^{k-1}$. Da $2^k\mid b-x$ e $2\mid b+x$ segue $2^{k+1}\mid(b-x)(b+x)$; inoltre $2^{k+1}\mid t^2$ per $k\ge3$. L'identità esatta

$$1+2^k-x^2=(b-x)(b+x)-t^2$$

produce il lifting. Il caso base $k=4$ è $9\pmod{16}$. Il caso $k=3$ non viene ignorato: $3\not\equiv5\pmod8$.

Per l'iniettività, $k=3$ si calcola direttamente. Nel passo successivo, per $q=2^{k-2}$, due indici bassi si riducono al modulo precedente; due indici alti si scrivono $q+r,q+s$ e si cancella il fattore coprimo $3^q$. Nel caso misto, la forma critica dà $(1+2^k)3^r\equiv3^s\pmod{2^{k+1}}$. La riduzione a $2^k$ forza $r=s$, e la cancellazione additiva lascia $2^k3^r\equiv0\pmod{2^{k+1}}$, impossibile per coprimalità di $3^r$. Quindi non c'è periodo positivo inferiore a $2^{k-2}$, mentre Level 23 fornisce la congruenza piena $3^{2^{k-2}}\equiv1$.

Un secondo percorso indipendente, verificato ma non duplicato nella release, usa `orderOf`: la formula completa dà ordine divisore di $2^{k-2}$, quella critica impedisce divisori di $2^{k-3}$; perciò l'ordine è esattamente $2^{k-2}$ e `pow_injOn_Iio_orderOf` dà l'iniettività.

## 2. Gauss snoc

Sia $r=R(w)$, $M=2^{|w|}$ e $x=R(w++[b])$. I bound canonici danno $r<M$ e $x<2M$. La riduzione delle congruenze modulo $M$ e la cancellazione coprima mostrano $x\equiv r\pmod M$. Quindi $x=r$ oppure $x=r+M$.

Indipendentemente, `parityWord_gaussCanonicalResidue` e `parityWord_succ` dimostrano che $R(w++[b])=R(w)$ esattamente quando il bit successivo di `parityVector` è $b$. Ciò seleziona il lift. Per `false` si ottiene la formula richiesta con il termine `if Odd ... then M else 0`; per `true`, stazionarietà esattamente quando l'input successivo è dispari. La congruenza `snoc_true` è semplicemente la congruenza canonica di Gauss applicata a $C_{\mathrm{true}}=3C+M$.

## 3. Blocchi tutti veri

L'induzione su $j,r$ dà

$$T^j(2^{j+r}-1)=3^j2^r-1.$$

Ogni input è dispari perché $3^j2^{r+1}-1$ è uno meno di un numero pari positivo. Per $j\le k$, $T^j(2^k-1)=3^j2^{k-j}-1$. Quindi `parityWord (2^k-1) k = replicate k true`, e Gauss ricostruisce $2^k-1$. Se `Nat.size n = L` e la parola è tutta vera, allora $n=2^k-1$. Ma $n<2^L$, mentre $k\ge L+1$ dà $2^{L+1}\le2^k$, quindi $2^L\le2^k-1$, contraddizione. Il caso $k=L$ non è escluso: $n=3$, $L=k=2$ ha parola `[true,true]`.

## 4. Euler drop e fascia

Se $C<(2^k-3^S)2^{L-1}$ e $2^{L-1}\le n$, allora $C<(2^k-3^S)n$, da cui la discesa per l'equivalenza esatta. La non-discesa minimale la rende impossibile.

Per la fascia, il minimale dà $gap\,n\le C$, e $2^{L-1}\le n$ dà $gap\,2^{L-1}\le C$. Moltiplicando per $2^S$:

$$gap\,2^{L-1}2^S\le C2^S\le(3^S-2^S)2^k,$$

con $gap=2^k-3^S$. Su una coda pari, $S,C$ restano congelati e si applica non-discesa a $k+m$ e `affine_identity_even_tail`, conservando il cap al tempo $k$. La forma è dunque

$$(2^{k+m}-3^S)2^{L-1+S}\le(3^S-2^S)2^k.$$

Nessuna tabella finita entra in queste prove.

## 5. Certificato piccolo e maestro

Le 16 prove fuel già disponibili danno un tempo $k\le150$ con orbita 1 per ogni $1\le n\le4096$. Ne segue $n^*\ge4097$ e $Nat.size(n^*)\ge13$ per ogni ipotetico minimale. Il master riutilizza esattamente la chiusura Level 23 sotto FSNT e NoCompWindow. Le leggi uniformi e il certificato piccolo non sono trasformati in premesse ulteriori né in una dimostrazione incondizionata delle frontiere.

## 6. Verifica

Il sorgente installato ha 3,828 linee e SHA-256 `63c6b86dab81a5341ec5299915dd2ec71c573d7c384f11dc0cb9f8cc557487bf`. Importa solo Mathlib, con predicati `Prop` come `abbrev`, nessun costrutto vietato e nessun `Fin.univ`. Build diretta, `lake env lean` e `lake build Collatz` passano con zero errori/warning. Tutte le 503 dichiarazioni hanno rapporti reali `#print axioms` contenenti soltanto sottoinsiemi di `propext`, `Classical.choice`, `Quot.sound`; 55 controlli pubblici passano. Ogni picco registrato è sotto 13 GB decimali.
