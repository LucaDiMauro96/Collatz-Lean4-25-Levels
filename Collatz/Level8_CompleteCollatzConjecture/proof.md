# Livello 8 — referto della formalizzazione

**Status: `PROVED #8` per il modulo maestro e le equivalenze condizionate.** Non è una prova incondizionata di Collatz.
`EffectiveBakerLogLinearTail`, `SharpCorrectionComparison`, `DiophantineFinitePrefixRigidity` e
`LyapunovDescentHypothesis` restano premesse aperte. Rigidità + Lyapunov bastano da sole per la conclusione accelerata,
quindi Baker/Sharp sono ridondanti nella chiusura combinata; Carry era già equivalente a Level 8.

Il gate Siege restituisce:

```text
PROVED #8. The argument was checked by: lean, model.
  self: PASS: lettura della copia pulita, clock, algebra, quantificatori, legacy, record e confini aperti; nessun gap trovato
  compute: PASS: 59687 assertion indipendenti su clock, coerenza, cassetto, periodi finiti, sharp e discesa
  lean: PASS: build diretta zero warning, Collatz 8714 job, completa 8726 job, 1878/1878 report standard e tipi confrontati
  model: PASS: otto audit finali accettati dopo riesecuzione; 1878 report pubblici, 3663 costanti e regressione TYPEHASH byte-identica
```

La build diretta non produce diagnostici; `lake build Collatz` completa 8.714 job e `lake build` 8.726 job. Tutte le
1.878 dichiarazioni pubbliche usano soltanto `propext`, `Classical.choice`, `Quot.sound`, e il census copre 3.663
costanti elaborate. Assembler, generatore assiomi/manifest e tabella sono byte-idempotenti. I dettagli sono in
`VERIFICATION.md`; gli hash in `checks/SHA256SUMS`.

Nessun controllo richiesto dal profilo adottato è stato saltato: `self`, `compute`, `lean`, `model`. La lettura `self`
non è indipendente. Sei report iniziali e otto audit finali sono stati accettati dopo riesecuzione personale. La vecchia
interfaccia Lyapunov senza frequenza è ritratta; i certificati `k≤19` e `S=1` sono prove, non campi aperti. Per i
Livelli 1–3 manca una baseline hash storica, esplicitamente segnalata dall'audit di provenance.

Segue la copia pulita dell'enunciato e dell'argomento controllato.

---

# Livello 8 — enunciato e argomento completo

## Enunciato verificato

`CollatzMasterArchitecture.lean`, con il solo `import Mathlib`, dimostra l'equivalenza standard/accelerata, le master
equivalences, la chiusura condizionata dai due gruppi `cycles` e `divergence`, e costruisce
`deltaZFC_collatz_hierarchy` con proof term effettivi. Non abita la congettura, la frontiera diofantea, la rigidità o
Lyapunov. Non nasconde che rigidità + Lyapunov bastano da sole per la conclusione accelerata.

## 1. Standard e accelerata

Siano `S(x)=x/2` per `x` pari e `S(x)=3x+1` per `x` dispari; sia `T(x)=x/2` per `x` pari e
`T(x)=(3x+1)/2` per `x` dispari. Un passo `T` pari è un passo `S`; un passo `T` dispari è la coppia
`x↦3x+1↦(3x+1)/2`.

Per induzione sul tempo accelerato, ogni stato `T^k n` occorre nella traiettoria standard: se il valore corrente è pari
si aggiunge un passo, se è dispari se ne aggiungono due. Quindi, se `T^k n=1`, la traiettoria standard raggiunge `1`.

Per la conversa si usa `StandardView`: ogni stato standard è `T^k n`, oppure è `3T^k n+1` con `T^k n` dispari. Il primo
caso si aggiorna con un passo pari o con la coppia dispari; il secondo si dimezza e ritorna al passo accelerato. Se lo
stato standard è `1`, il secondo caso è impossibile perché `3T^k n+1≠1`. Segue `acceleratedCollatz_iff_standardCollatz`.

I casi `n=1` e zero non vengono confusi: `1` usa tempo zero, mentre zero resta fisso e non raggiunge `1`.

## 2. Master equivalences

### Carry

La taglia minore implica valore minore per monotonia di `Nat.size`. Carry quindi fornisce discesa stretta per ogni `n>1`,
con `2↦1` calcolato. Per induzione forte, da `T^k n<n` si applica l'ipotesi al valore positivo più piccolo e si
concatenano i tempi: Carry implica l'arrivo a `1`. Viceversa, l'arrivo a `1` da `n≥3` ha tempo positivo e dà il secondo
disgiunto Carry. Quindi `Accelerated ↔ Carry`.

### Boundedness e cicli banali

Da un'orbita limitata, il cassetto dà `i<j` con iterati uguali. Per determinismo, `T^(j−i)(T^i n)=T^i n`, quindi si
incontra un punto di periodo positivo. La positività si propaga; l'esclusione dei cicli lo identifica come `1` o `2`,
e nel secondo caso `T(2)=1`.

Viceversa, se `T^m n=1`, il prefisso finito è limitato e la coda `1↔2` è limitata da `2`. Inoltre, dato un periodo `p>0`
e un arrivo `T^m n=1`, riducendo `m` modulo `p` si scrive il punto periodico come un iterate di `1`, i cui valori sono
solo `1,2`. Segue l'esclusione di tutti gli altri cicli. Quindi
`Accelerated ↔ GlobalOrbitBounded ∧ OnlyTrivialPositiveCycles`.

### BoxPointwise

`BoxPointwise P` è `∀n,0<n→P n`; specializzando `P n := ∃m,T^m n=1` si ottiene esattamente la conclusione accelerata.
`1≤n` e `0<n` sui naturali sono equivalenti per `omega`. Non interviene alcun operatore modale esterno.

## 3. Cicli: casi finiti e confronto residuo

Per `1≤k≤19`, l'equazione affine e il bound di correzione danno il cutoff ottimale `n≤572`, con caso estremo
`(k,S)=(16,10)` e rapporto `3713600/6487`. Il candidato forzato `573` fallisce. L'orbita effettiva viene quindi
certificata con `decide` ordinario su `Fin 573 × Fin 20`: 10.830 casi non banali. Ogni ritorno positivo in quel range è
`n=1∨n=2`, senza richiedere periodo minimale.

Per `S=1`, la posizione `i` dell'unico passo dispari dà `C=2^i`; la classificazione effettiva produce `(n,k,i)=(1,2,0)`
oppure `(2,2,1)`. La conclusione più forte `n=1` richiede separatamente che il punto iniziale sia dispari. Resta quindi
il residuo large-period con `S≠1`.

Per `n≥3`, `19<k`, ritorno effettivo e `S=cycleOdds n k`, la positività della correzione dà `3^S<2^k`. Con
`A=2^k`, `B=3^S`, `Q=2^(k−S)` e `C=n(A−B)`, il bound `C+A≤BQ` dà

$$(n+1)(A-B)=C+(A-B)\le B(Q-1).$$

Quindi `0<x=(A−B)/B≤(Q−1)/(n+1)≤(Q−1)/4`, e

$$Δ=\log(1+x)<x\le\operatorname{SharpLinearUpper}(n,k,S).$$

Il lower bound di Baker dà `c/k^κ≤Δ`. Se `SharpCorrectionComparison` afferma `Upper≤c/k^κ` sullo stesso
`ResidualLargeCycleData`, si ottiene una contraddizione. Senza il confronto, `c/k^κ≤Δ<Upper` non esclude nulla. Così
`cycles` chiude tutti i cicli positivi non banali, convergenti e non-convergenti, mantenendo aperto il confronto [H].

## 4. Divergenza: rigidità e Lyapunov

`DiophantineFinitePrefixRigidity` fornisce, per ogni `n>1`, il `limsup` della frequenza dei passi dispari sotto
`θ=log 2/log 3`. `LyapunovDescentHypothesis` trasforma questa premessa in `∃N≥1,T^N n<n`. La rigidità viene applicata
alla stessa `n`; la frequenza non viene omessa.

La discesa stretta dà boundedness per induzione forte: il caso `1` ha coda limitata, e per `n>1` il prefisso finito si
limita per somma mentre la coda più piccola è coperta dall'ipotesi induttiva. Si applica poi boundedness + esclusione
dei cicli, ottenendo l'arrivo a `1`. L'equivalenza standard/accelerata fornisce anche la seconda conclusione.

In modo indipendente, `accelerated_of_legacy_rigidity_and_lyapunov` evita il giro bounded/cicli e usa direttamente
`reachesOne_of_strictDescent`. Quindi rigidità + Lyapunov bastano da sole: Baker e confronto sono ridondanti nella
chiusura combinata, ma restano necessari nel prodotto autonomo che esclude i cicli tramite Baker.

## 5. Record gerarchico

Il modulo include i proof term dei livelli precedenti, senza importarli e senza duplicare il core del Livello 3. Il
record `DeltaZFC_Collatz_Hierarchy` è un `Type`, non una collezione di etichette `Prop`:

- `terras_density := CollatzDeltaErgodic.terras_density`;
- `korec_density_one := CollatzSublinearEntropy.korec_dyadic_density_one`;
- `boehm_sontacchi :=` identità intera del core Level 3;
- `coherent_2adic_witness := Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natTo2Adic 1`;
- `constructive_pigeonhole :=` il teorema `i+p≤2^L` di Level 5;
- `legendre_criterion :=` il teorema installato con denominatore ridotto `q.den`;
- `small_period_19 :=` il certificato ordinario `Fin 573 × Fin 20`;
- `standard_equivalence := acceleratedCollatz_iff_standardCollatz`;
- `master_equivalences := collatz_master_equivalences`;
- `conditional_frontier_closure := collatz_of_diophantine_and_descent_frontier`.

Ogni campo è quindi un proof term, non una proposizione con nome suggestivo. Il campo condizionato quantifica sui due
input aperti, ma il record non ne contiene un abitante. Le equivalenze sono ZFC e non usano `Δ_MK`.

## 6. Confini finali

Il record non trasforma densità in verità puntuale, il cassetto in esclusione dei cicli o i dati affini in orbite. Il
certificato finito non copre `k>19`; `S=1` non è il caso generale. Baker non conclude senza confronto. La rigidità è un
input aperto separato nel ramo divergenza. Rigidità + Lyapunov bastano da sole per la conclusione, e Carry era già
equivalente a Level 8. Non segue alcuna dimostrazione incondizionata di Collatz.
