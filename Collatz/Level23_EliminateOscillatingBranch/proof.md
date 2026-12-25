# Level 23 — Eliminate Oscillating Branch

**Status:** `PROVED #11. The argument was checked by: lean, model.` La chiusura di Collatz è condizionata a `FiniteSupportNonTrapping` e `NoCompensatedDropWindow`, che restano OPEN. La formula di Eulero, le code pari, la riduzione logica, i certificati finiti e il motore ciclotomico sono dimostrati; non viene presentata una prova incondizionata della congettura.

Il gate è in `checks/siege-gate.log`; la tabella completa degli assiomi è in `VERIFICATION.md`. Non sono stati usati risultati bibliografici esterni e nessuna revisione umana indipendente è stata effettuata.


## Enunciato

Il modulo autonomo dimostra, in Lean 4/Mathlib e con soltanto i tre assiomi standard:

1. la formula esatta di Eulero per `cycleCorrection`, i cap geometrici, il bound da ultimo passo dispari e il congelamento sulle code pari;
2. la non-discesa di un minimale lungo una coda pari;
3. `NoCompensatedDropWindow → OscillatingNonCompensation` e la chiusura di Collatz sotto `FiniteSupportNonTrapping` e `NoCompensatedDropWindow`, entrambe premesse esplicite;
4. una finestra stretta con $1\le k\le150$ per ogni $3\le n\le4096$;
5. la soglia critica esatta per ogni parola non ribelle e i massimi congiunti fino a lunghezza 12;
6. il lifting ciclotomico per potenze di 3 e l'aggiornamento cronologico della correzione.

Non viene dimostrata né assunta alcuna frontiera aperta e non viene presentata una prova incondizionata di Collatz.

## 1. Formula di Eulero e cap

Per $j<k$ si definisce il termine

$$3^{S_k-1-S_j}2^j$$

quando l'input al tempo $j$ è dispari, e zero altrimenti; $S_k=cycleOdds(n,k)$. La somma su `List.range k` è `weightedOddSum n k`.

Se $j<k$ è un input dispari, il passo $j$ stesso dà $S_j<S_k$. Quindi, aggiungendo un nuovo passo dispari, ogni vecchio termine viene triplicato senza errori da sottrazione naturale. Il nuovo termine è $2^k$. Un passo pari lascia invariati tutti i termini. Le due ricorrenze coincidono quindi con quella di `cycleCorrection`, da cui

$$cycleCorrection(n,k)=weightedOddSum(n,k).$$

Dal cap già dimostrato e da $S_k\le k$ segue anche

$$C_k2^{S_k}\le(3^{S_k}-2^{S_k})2^k,$$

oltre alla forma troncata $C_k\le(3^{S_k}-2^{S_k})2^{k-S_k}$. Se l'ultimo input è dispari, il solo nuovo termine dà $2^{k-1}\le C_k$.

## 2. Code pari e ramo oscillante

Se per $0\le j<m$ l'input al tempo $k+j$ è pari, induzione dà

$$S_{k+m}=S_k,\qquad C_{k+m}=C_k.$$

L'identità affine al tempo $k+m$ diventa quindi

$$2^{k+m}T^{k+m}(n)=3^{S_k}n+C_k.$$

Il numeratore resta congelato: non viene introdotto alcun fattore $2^m$ a destra. Per un minimale e $k+m>0$, la non-discesa dà

$$2^{k+m}n\le3^{S_k}n+C_k,$$

escludendo la disuguaglianza stretta opposta. Il caso $k+m=0$ si riduce a $n<n$ ed è falso.

`NoCompensatedDropWindow` richiede, per ogni minimale $n\ge4097$ e ogni $k\ge1$ con $3^{S_k}<2^k$, la disuguaglianza $C_k<(2^k-3^{S_k})n$. Se il ramo oscillante compensato esistesse, un suo tempo $k\ge1$ fornirebbe invece $(2^k-3^{S_k})n\le C_k$, contraddizione. La soglia $n\ge4097$ è già certificata dal Level 22. La chiusura del Level 22 dà allora il teorema condizionato desiderato, con FSNT e NoCompWindow ancora aperte.

## 3. Certificato $3\le n\le4096$

I 16 certificati fuel forniscono, per ogni $1\le n\le4096$, un tempo $k\le150$ con orbita uguale a 1. Se $n\ge3$, il tempo è positivo e $1<n$. L'equivalenza additiva di discesa dà

$$C_k+3^{S_k}n<2^kn.$$

Poiché $n>0$, ne segue $3^{S_k}<2^k$; la forma sottrattiva esatta dà quindi $C_k<(2^k-3^{S_k})n$. Non viene eseguita una nuova ricerca monolitica.

## 4. Soglia critica e massimi

Per una parola non ribelle, il gap $g=2^k-3^S$ è positivo e si definisce

$$n_{\mathrm{crit}}=C/g+1.$$

Il lemma naturale `Nat.div_lt_iff_lt_mul` dimostra, senza approssimazioni,

$$n_{\mathrm{crit}}\le n\iff C<g\,n.$$

Quindi la soglia è minima: vale a $n_{\mathrm{crit}}$ e fallisce sotto di essa.

`boolWords` enumera ricorsivamente ogni parola della lunghezza prescritta, e `mem_boolWords_iff` lo dimostra, inclusi i casi vuoti e l'ultimo bit. I valori ribelli sono scartati sia dalla correzione massima sia dalla soglia massima. Un solo fold per profondità calcola la coppia $(\max C,\max n_{\mathrm{crit}})$, con bound su ogni parola tramite il massimo componente a componente.

Le coppie certificate per $k=0,\dots,12$ sono:

| $k$ | $(\max C,\max n_{\mathrm{crit}})$ |
|---:|---:|
| 0 | (0,0) |
| 1 | (0,1) |
| 2 | (2,3) |
| 3 | (4,1) |
| 4 | (20,3) |
| 5 | (76,16) |
| 6 | (152,5) |
| 7 | (520,12) |
| 8 | (1688,130) |
| 9 | (3376,13) |
| 10 | (10640,37) |
| 11 | (21280,17) |
| 12 | (65888,35) |

Sono valori soltanto sulle parole non ribelli, non il massimo su tutte le parole.

## 5. Motore ciclotomico

Sia $A=a^e$ con $a$ dispari. Se $A\equiv1\pmod{2^k}$, allora $2\mid A+1$ e

$$(1-A)(A+1)=1-A^2.$$

Quindi $A^2\equiv1\pmod{2^{k+1}}$. Poiché $A^2=a^{2e}$ con $2e=e\cdot2$, si ottiene il lifting. La base è $3^2\equiv1\pmod8$, e per induzione

$$3^{2^{k-2}}\equiv1\pmod{2^k}\qquad(k\ge3).$$

Il caso $k=2$ è separatamente refutato: $3\not\equiv1\pmod4$. Non si afferma che l'esponente sia l'ordine esatto. L'aggiornamento `wordCorrection_snoc` è la stessa ricorrenza cronologica già dimostrata nel nucleo.

## 6. Verifica

Il sorgente installato importa solo Mathlib, usa `warningAsError`, predicati `Prop` come `abbrev`, nessun costrutto vietato e nessuna enumerazione monolitica. Build diretta, `lake env lean` e `lake build Collatz` passano con zero errori/warning. Tutte le 450 dichiarazioni hanno rapporti `#print axioms` reali contenenti soltanto sottoinsiemi di `propext`, `Classical.choice`, `Quot.sound`; 50 controlli pubblici passano. Il picco massimo è 11.574.628.352 byte, sotto 13 GB decimali.
