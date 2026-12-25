# Status

**PROVED #31. The argument was checked by: lean, model.**

Il gate riporta inoltre il controllo `compute`: build diretta, `lake build Collatz` (8721 job), `lake build` (8733 job), 352/352 rapporti con soli assiomi standard, ricalcolo completo dei dati finiti e lettura indipendente senza gap. Nessun controllo richiesto è stato saltato.

Il risultato non abita `UniformNegativeDrift barrierPotential`: la contrazione è dimostrata soltanto per `3≤n<16384` e la convergenza di Collatz compare esclusivamente come conclusione condizionale. Non viene affermata una prova incondizionata di Collatz né una discesa di valore dal calo del potenziale.

# Livello 14 — dimostrazione e frontiera

## 1. Taglio posizionale e carry

Sia `q=2^p>0`. La divisione con resto dà `n=hi*q+lo`, con `lo<q`, e `3lo+1=cq+r`, con `r<q`. Sostituendo e riordinando nel semianello dei naturali:

$$3n+1=3hiq+3lo+1=(3hi+c)q+r.$$

Poiché `lo≤q-1`, vale `3lo+1≤3q-2<3q`, quindi `c<3`, ossia `c∈{0,1,2}`. L'unicità di quoziente e resto fornisce anche `(3n+1)/q=3hi+c` e `(3n+1)%q=r`. Queste formule valgono senza parità né `p≥1`; il pacchetto richiesto `odd_positional_cut` conserva comunque quelle ipotesi. A `p=1`, se `n` è dispari, `lo=1` e `c=2`.

## 2. Barriera del doppio zero

Supponiamo `hi%4=0` e scriviamo `hi=4u`. Dal taglio e da `c≤2` segue

$$3n+1=2^{p+2}(3u)+(c2^p+r),$$

con `c2^p+r<2^{p+2}`. Il blocco basso non può quindi modificare il coefficiente sopra il taglio `p+2`. Inoltre `(3hi+c)/4=3u`. Il lemma installato `Nat.testBit_two_pow_mul_add` riduce ogni `testBit j` con `j≥p+2` al bit `j-(p+2)` di `3u`. Due input con lo stesso `u` hanno quindi gli stessi bit alti, indipendentemente da `lo`.

La portata è esattamente un passo affine. Gli input 17 e 19 a `p=2` condividono il primo quoziente alto, ma le orbite accelerate al tempo due sono 13 e 44 e differiscono nel bit 5. Perciò il teorema non viene usato come una cascata globale non dimostrata.

## 3. Transizioni XOR e run massimali

La lista `Nat.bits` è little-endian. `transitionCount` confronta ogni bit col successivo e include il confronto dell'ultimo bit con lo zero implicito. Ogni run massimale di uno ha una transizione superiore `1→0`; ha anche una transizione inferiore `0→1`, salvo il run che tocca il bit zero. Se `r=maximalOneRuns n` e `t=bitIslands n`, ne segue

$$t+(n\bmod2)=2r.$$

Il modulo dimostra questa identità mediante `transitionCount_eq_two_sided_runs` e `oneRunsFrom_false`, senza identificare `t` con `r`. Poiché ogni numero positivo contiene un run, `t=0 ↔ n=0`. Le ricorrenze locali per `2n`, `2n+1`, il punto `testBit` dello XOR e i bound `t≤2popCount n`, `t≤size n` completano la semantica.

## 4. Certificato di contrazione finita

Il potenziale è `P(n)=Nat.size n+Nat.popCount n+bitIslands n`. `GoodAt n k` contiene esattamente `1≤k`, `k≤15*Nat.size n` e `P(orbit n k)<P n`. Ogni lista di testimoni viene controllata da `checkChunk` con riduzione ordinaria; `checkChunk_sound` trasforma il risultato booleano in `ChunkValid`.

Per induzione sulla lista, `ChunkValid.in_range` copre ogni intero fra `start` e `start+length`. `ChunksValid` concatena blocchi il cui inizio è incrementato della lunghezza precedente, quindi `ChunksValid.in_range` copre l'unione senza buchi. I 127 blocchi hanno 125×129+2×128=16.381 elementi e `totalLength_allChunks=16381` per riduzione. Da `3≤n<16384` segue il testimone esistenziale richiesto. La minimalità dei tempi non entra nella prova: ogni `k` è controllato direttamente dal kernel.

I testimoni espliciti sono `19,k=4→11` con `P:11→10`, `27,k=3→31` con `P:12→11`, e `850,k=1→425` con `P:23→21`. L'audit esterno ha verificato tutti i tempi precedenti e successivi entro i bound 75, 75 e 150. Il massimo primo tempo esterno è 105 a 13449. Nessuno di questi fatti numerici viene scambiato per una prova di drift fuori dall'intervallo.

Nei moduli indipendenti sotto `work/integration/audits/`, `bitIslands` da solo non può decrescere da 3 e `popCount` da solo non può decrescere da 4: il valore iniziale è 1 e ogni punto dell'orbita positiva ha valore almeno 1. Inoltre `P` può calare mentre il valore cresce, come in `5→8` e `27→31`; non viene quindi usata un'induzione sul valore.

## 5. Chiusura condizionale

`UniformNegativeDrift P` richiede per ogni `n≥3` un tempo positivo e limitato con `P(orbit n k)<P n`. Sotto questa premessa, l'induzione forte su `q=P n` dimostra che ogni input positivo raggiunge 1: i casi 1 e 2 sono immediati; per `n≥3`, il punto successivo ha potenziale minore e resta positivo, quindi si applica l'ipotesi induttiva e si concatenano i tempi.

Per la forma standard, ogni passo accelerato pari è un passo standard; ogni passo accelerato dispari è la composizione di `n↦3n+1` e della divisione per due. La raggiungibilità è transitiva, quindi ogni punto dell'orbita accelerata è raggiunto dall'orbita standard. Ne segue

$$UniformNegativeDrift(P)\rightarrow AcceleratedCollatzConjecture\land StandardCollatzConjecture.$$

Il teorema specializzato `collatzConjectures_of_barrierPotentialDrift` mantiene l'ipotesi esplicita. Il certificato per `n<16384` non la scarica. Non si afferma il drift globale né Collatz.

## 6. Verifica, controlli saltati e fonti

I dettagli degli otto componenti Ultramath accettati e i replay numerici sono in `notes.md`, `checks/` e `work/integration/`. La tabella completa degli assiomi è in `VERIFICATION.md`; il manifest deterministico è `checks/SHA256SUMS`. Nessun controllo numerico o modello è sostituito dal solo successo della build.

La ricerca bibliografica ha consultato come contesto Jeffrey C. Lagarias, *The 3x+1 Problem: An Overview*, arXiv:2111.02635. Non viene applicato alcun teorema esterno al potenziale o alla barriera; gli enunciati principali sono verificati nel modulo Lean installato e i controesempi supplementari nei moduli di audit inclusi nella release.
