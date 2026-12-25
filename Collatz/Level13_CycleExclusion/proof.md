# Status

**NOT YET — l'obiettivo generale a 1 picco per ogni `r` non è chiuso.**

Il modulo compila e supera tutti gli audit, ma certifica l'esclusione a 1 picco soltanto per `r ≤ 64`. Non contiene una dimostrazione del teorema generale di Steiner per ogni `r`, e `onePeak_parameters_trivial_of_forall_gap` viene usato soltanto come implicazione strutturale: il gap per ogni `r ≥ 2` non viene asserito.

Tutti gli altri enunciati principali sono incondizionati in ZFC: formula unimodale, equivalenza diofantea, identità affine multi-blocco, esclusione dei cicli `K ≤ 32`, esclusione a 1 picco per `r ≤ 64`, e discesa numerica per `3 ≤ n < 65536`. Non viene affermata la convergenza globale di Collatz.

# Livello 13 — Risultati dimostrati e frontiera esatta

## 1. Blocco unimodale e diofantea

Per `n = 2^r*m-1`, con `1 ≤ m`, il calcolo degli `r` passi dispari fornisce l'invariante sottrazione-free

$$acceleratedOrbit(n,r)+1 = 3^r m.$$

Se `2^e ∣ 3^r*m-1`, la coda di `e ≥ 1` passi pari dà

$$acceleratedOrbit(n,r+e) = (3^r m-1)/2^e.$$

Il ritorno a `n` equivale allora a

$$(2^{r+e}-3^r)m = 2^e-1,$$

con `3^r < 2^(r+e)`. La disuguaglianza segue dall'equazione stessa quando `m,e ≥ 1`. La direzione inversa non richiede un'ipotesi di divisibilità aggiuntiva: l'equazione implica `2^e*n+1 = 3^r*m`, quindi `2^e ∣ 3^r*m-1`.

Le ipotesi sono necessarie. A `(r,e,m)=(1,3,1)` il tempo 4 è chiuso, ma i lati sono 13 e 7, e `2^3` non divide 2. A `e=0`, la sottrazione naturale troncata produce un'equazione spuria. Questi controesempi sono formalizzati, non soltanto commentati.

## 2. Finestra archimedea e certificato `r ≤ 64`

Sia `D = 2^(r+e)-3^r`. Dall'equazione segue `0 < D ≤ 2^e-1`, e quindi

$$2^{r+e-1} < 3^r < 2^{r+e}.$$

Le finestre per valori diversi di `e` sono disgiunte; `e` è unico e

$$e = Nat.size(3^r)-r.$$

Per `r = 1`, l'unica soluzione positiva è `e = m = 1`, cioè `n = 1`, il rappresentante del ciclo banale `1 ↔ 2`.

Per `2 ≤ r ≤ 64`, 63 certificati kernel separati dimostrano sia il gap

$$2^e \le 2^{r+e}-3^r,$$

sia la non-divisibilità `¬(2^(r+e)-3^r) ∣ 2^e-1`. Ciascuno di questi fatti contraddice l'equazione con `m ≥ 1`. Quindi ogni eventuale soluzione non banale a 1 picco con `r ≤ 64` è esclusa incondizionatamente.

Il teorema `onePeak_parameters_trivial_of_forall_gap` dimostra soltanto che un'eventuale prova dello stesso gap per ogni `r ≥ 2` chiuderebbe il caso generale. Non è una prova del gap e non viene contata come esclusione per ogni `r`.

## 3. Identità affine generale multi-picco

Per un blocco `(r,e)`, con `k = r+e`, l'equazione esatta fra endpoint è

$$2^k y = 3^r x + (3^r-2^r).$$

Per una catena di blocchi, con `K = Σ(r_i+e_i)` e `S = Σr_i`, la composizione dà

$$2^K x_t = 3^S x_0 + C,$$

dove

$$C = \sum_i 2^{K_{i-1}}3^{S-S_i}(3^{r_i}-2^{r_i}).$$

I fattori pesano il blocco `i` con i denominatori precedenti e con le potenze di 3 dei blocchi dispari successivi. Per una catena non vuota con ogni `r_i > 0`, `C > 0`. Su un ciclo chiuso con `n > 0`,

$$(2^K-3^S)n = C,$$

quindi `3^S < 2^K` e `n = C/(2^K-3^S)` (con la disuguaglianza di divisibilità naturale corrispondente). Il componente distingue esplicitamente le equazioni affini fisse dalla realizzazione effettiva di una parola di parità.

## 4. Bound ed esclusione per `K ≤ 32`

La stima sharp sulla correzione è

$$C + 2^K \le 3^S 2^{K-S}.$$

Su un ciclo, `D = 2^K-3^S > 0` e `D n = C`. Pertanto

$$n \le \frac{3^S2^{K-S}-2^K}{D}.$$

La massimizzazione razionale su `K ≤ 32` dà il massimo a `(K,S)=(27,17)`:

$$\frac{132105309184}{5077565} = 26017.453087060432\ldots$$

Quindi ogni eventuale ciclo di lunghezza positiva `K ≤ 32` ha `n ≤ 26017`. Il modulo usa il bound leggermente più largo `n < 32768` per una tabella cross-moltiplicata che evita ogni divisione.

Uno scanner fuso prova per induzione la correttezza della ricerca di ritorno. Centoventotto chunk da 256 input coprono `[0,32768)`, saltando `n < 3`. Il teorema finale `acceleratedOrbit_ne_of_le_32` afferma che per `n ≥ 3` nessun `1 ≤ k ≤ 32` restituisce `n`. Il tempo zero e i rappresentanti banali 1 e 2 non sono confusi con cicli non banali.

## 5. Discesa numerica per tutti gli input fino a 65535

`descentSearch` mantiene lo stato corrente, quindi non ricalcola l'orbita da zero a ogni candidato. Il teorema induttivo `descentSearch_some` prova sia la correttezza sia la minimalità del primo testimone. Ogni chunk contiene al massimo 256 input, e 16 gruppi bilanciati compongono tutti i 65.533 casi.

Il teorema finale è

$$\forall n,\ 3 \le n < 65536 \Rightarrow
  \exists k,\ 1 \le k \le 15\,Nat.size(n)\land acceleratedOrbit(n,k)<n.$$

A `n = 27`, il primo testimone è `k = 59`, con `acceleratedOrbit 27 59 = 23`; `k = 70` è un testimone non minimale con valore 1. Il massimo rapporto `k/size` è `59/5 = 11.8`, unico a 27, e il massimo tempo è 135, unico a 35655.

L'audit numerico mostra anche che `12` è la minima costante intera universale su questo intervallo finito: `11` fallisce solo a 27 e 31. Il teorema Lean consegnato conserva la costante richiesta 15; non presenta la minimizzazione numerica come un teorema Lean separato.

## 6. Confine per il futuro Livello 14

L'idea `S ≤ 68` o `t ≤ 5` non è giustificata dai risultati ottenuti:

- `S` è il totale dei passi dispari, mentre il parametro letterario conta i minimi locali/blocchi `t`;
- `3^S < 2^K` dà solo una limitazione inferiore su `K`, non superiore;
- la condizione Legendre aggiuntiva su un ciclo è `2K(2^K-3^S) ≤ 3^S log 3`, ma non segue dall'equazione o dal bound sharp; il ritorno banale `(1,8,4,175)` la fallisce;
- esiste una famiglia affine astratta illimitata con `S = 4`, `n = 3` che soddisfa equazione e sharp bound senza fornire una parola di parità reale;
- le coppie convergenti residue richiedono sia integrali e divisibilità sia realizzazione effettiva della parola di parità.

Una riduzione utile ottenuta dalla discesa è invece che un ciclo non banale non può avere minimo inferiore a 65536: applicando la discesa al suo minimo si otterrebbe un altro elemento del ciclo più piccolo. Questo è un lower-height bound, non un'esclusione globale.

## 7. Verifica e apertura residua

La build diretta, `lake build Collatz` e `lake build` passano senza errori o warning. Tutti i 571 rapporti pubblici contengono solo `propext`, `Classical.choice`, `Quot.sound`; ci sono 17 attributi `simp`, zero apostrofi e zero dichiarazioni private. Gli audit indipendenti e i test fail-closed passano.

**Apertura residua:** manca una dimostrazione formale dell'esclusione a 1 picco per `r > 64`. Il certificato `2 ≤ r ≤ 64` e l'implicazione strutturale non la sostituiscono. Il gate sull'obiettivo originale resta quindi **NOT YET**, non `PROVED`.
