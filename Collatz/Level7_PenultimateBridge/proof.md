# Livello 7 — referto della formalizzazione

**Status: `PROVED #11` per il modulo autonomo e la chiusura condizionata.** Non è una prova incondizionata di Collatz
e non è una dimostrazione che i due principi siano minimali o indipendenti. `CarryOverflowNonPersistence ↔ Level8` è
dimostrato nel modulo; il campo Baker è ridondante nel teorema centrale. L'eventuale esclusione dei cicli dal solo
lower bound numerico resta **OPEN #3** e non è una dipendenza del goal.

Il gate Siege restituisce:

```text
PROVED #11. The argument was checked by: lean, model.
  self: PASS: lettura della copia pulita, algebra, quantificatori, tutti i casi, adapter e confini aperti; nessun gap trovato
  compute: PASS: 15299 assertion indipendenti su 129 dati affini, 10830 orbite, 2176 prefissi bit, sharp bounds, famiglia e Carry
  lean: PASS: build diretta zero warning, Collatz 8713 job, completa 8725 job, 245/245 report standard e tipi confrontati
  model: PASS: tre audit integrati accettati dopo riesecuzione; corretto il parsing attributi e verificati 182/182 teoremi piu' cross-level
```

La build diretta non produce diagnostici; `lake build Collatz` completa 8.713 job e `lake build` 8.725 job. Tutti i
245 report pubblici usano soltanto `propext`, `Classical.choice`, `Quot.sound`; il certificato finito non usa assiomi.
Assembler, generatore assiomi/manifest e tabella sono byte-idempotenti. La tabella completa è in `VERIFICATION.md` e
gli hash in `checks/SHA256SUMS`.

Il certificato copre `3≤n≤572`, `1≤k≤19`, con cutoff affine ottimale 572. Il bound sharp è
`Δ≤log((2^(k−S)+3)/4)` e `Δ<(2^(k−S)−1)/4`, ma non contraddice una coda polinomiale di Baker sui dati scalari. La
famiglia infinita è affine, non una collezione di cicli. `SharpCorrectionComparison` resta un input aperto sullo stesso
testimone effettivo. Il pacchetto centrale ha i due campi richiesti, ma `penultimateCollatzBridge_iff` lo identifica
con Baker ∧ Level 8.

Nessun controllo richiesto dal profilo adottato è stato saltato: `self`, `compute`, `lean`, `model`. La lettura `self`
non è indipendente. Otto report iniziali e tre audit finali sono stati accettati dopo riesecuzione personale; il primo
report release è stato respinto per 14 `@[simp]` mancanti e accettato solo dopo aver verificato 182/182 teoremi.

Le fonti consultate sono in `work/BakerRhinSources.md`: Matveev (2000), Simons–de Weger v1.44 (2010), roadmap Tau
Ceti pinned, con riferimenti a Rhin e Baker. Il testo originale di Rhin non è dichiarato letto per limiti di accesso;
il full text di Baker non è stato letto. Non si rivendica una riproduzione formale di quei teoremi, né una generalizzazione
della famiglia a esponente reale oltre il caso esplicito `c=κ=1` e il teorema Lean con `kappa : ℕ`.

Segue la copia pulita dell'enunciato e dell'argomento controllato.

---

# Livello 7 — enunciato e argomento completo

## Enunciato verificato

`CollatzPenultimateBridge.lean`, con il solo `import Mathlib`, dimostra bound sharp per la forma logaritmica di ciclo,
un certificato di esclusione per periodi `1≤k≤19`, la cancellazione di `Nat.size`, le conseguenze dinamiche di Carry e
la chiusura condizionata `level7_penultimate_implies_level8`.

Non abita `EffectiveBakerLogLinearBound`, `CarryOverflowNonPersistence`, `SharpCorrectionComparison` o Level 8. Non
afferma che il lower bound numerico di Baker escluda i cicli senza un confronto aggiuntivo. Non afferma che i due campi
siano indipendenti: dimostra invece `CarryOverflowNonPersistence ↔ Level8` e
`PenultimateCollatzBridge ↔ EffectiveBakerLogLinearBound ∧ Level8`.

## 1. Bound sharp della forma logaritmica

Siano `n≥3`, `A=2^k`, `B=3^S`, `Q=2^(k−S)`, con `B<A`, `n(A−B)=C` e `C+A≤BQ`. Ogni sottrazione nell'equazione nat
viene convertita a `ℝ` soltanto dopo `B≤A`. Allora

$$(n+1)(A-B)=C+(A-B) \le B(Q-1).$$

Dividendo per `B>0` e `n+1>0` si ottiene

$$0<x:=\frac{A-B}{B}\le\frac{Q-1}{n+1}\le\frac{Q-1}{4}.$$

Poiché `Δ=k log 2−S log 3=log(A/B)=log(1+x)`, monotonia del logaritmo e `log(1+x)<x` per `x>0` danno

$$Δ\le\log\left(1+\frac{Q-1}{n+1}\right)
 \le\log\left(\frac{Q+3}{4}\right),$$

e

$$Δ<\frac{Q-1}{n+1}\le\frac{Q-1}{4}.$$

Le equivalenze `normalized_gap_le_iff_correction_real` e `normalized_gap_eq_iff_correction_real` mostrano che la stima
retaining-`n` è sharp rispetto al bound di correzione; non rivendicano un caso di uguaglianza su un ciclo effettivo.
Il caso degenere con gap nullo mostra perché `B<A` sia indispensabile per la forma stretta.

## 2. Perché Baker non conclude da solo

Per `t≥3`, poniamo `(n,k,S,C)=(3,2t,t,3(4^t−3^t))`. Allora `3^t<4^t`, l'equazione è esatta e

$$C+4^t=4^{t+1}-3^{t+1}\le6^t.$$

Il caso `t=3` è `175≤216`; l'induzione successiva verifica la disuguaglianza senza sottrazioni troncate nascoste. Inoltre

$$Δ=2t\log2-t\log3=t\log(4/3)>\frac t5.$$

Fissati `c>0`, `κ : ℕ` e `K0`, per `t` abbastanza grande si ha `2t>K0` e `(2t)^κ≥1`, quindi

$$\frac{c}{(2t)^κ}\le c<\frac t5<Δ.$$

Il teorema Lean generale usa esponente naturale; il caso esplicito `c=κ=1` è anche un'istanza del formato reale del
brief e basta a esibire la compatibilità senza alcuna generalizzazione non formalizzata. Dunque lower bound polinomiale,
equazione, segno e bound di correzione sono compatibili su una famiglia infinita di dati
affini. L'upper bound `(2^t−1)/4` è esponenziale e non produce contraddizione. Questi dati non costruiscono un'orbita
chiusa e non confutano Collatz: confutano solo l'inferenza sui quattro scalari.

Per un qualsiasi predicato `Admissible`, `SharpCorrectionComparison` richiede `Upper≤c/k^κ` sullo stesso testimone.
`no_gap_of_sameWitnessComparison` combina `L≤Δ`, `Δ<U` e `U≤L` per ottenere `False`. Senza quest'ultimo confronto non
c'è contraddizione; per dati effettivi esso deve essere dimostrato separatamente o mantenuto [H].

## 3. Conversioni Baker–Rhin condizionate

Per `B>0`, `Real.log B` e `Real.exp` danno l'identità algebrica

$$\exp(-A(1+\log B))=\frac{\exp(-A)}{B^A}.$$

`effectiveTail_of_exponential` usa questa identità per passare da un input esponenziale alla coda polinomiale; non aggiunge
esclusione finita. La specializzazione `effectiveTail_of_matveev_eight_eight` mantiene l'input esterno come argomento.

Per Rhin, `renormalize_oddCount` richiede esplicitamente `rS≤k` e converte `aS^(−κ)` in `(ar^κ)k^(−κ)`. Il segno
`3^S<2^k` fornisce il rapporto inferiore necessario, non quello superiore. `rhin_normalizing_constant` prova solo
un'identità esponenziale e non sostituisce la costante normalizzata con `1`.

Le fonti esterne sono [L], non teoremi importati. Le ipotesi `ExponentialTwoLogBound` e `OddCountPolynomialBound`
restano definizioni di interfaccia.

## 4. Cutoff affine e certificato orbitale fino a 19

Sia `Λ=A−B>0`. La forma scaled del bound è `2^S(C+A)≤BA`. Con `C=nΛ` e `Q=2^(k−S)` si ricava

$$nΛ+A≤BQ,\qquad n≤\frac{BQ-A}{Λ}.$$

Per `1≤k≤19`, `S≤k`, l'analisi intera delle 129 coppie con gap positivo dà massimo `572`, a `(k,S)=(16,10)`, dove il
rapporto è `3713600/6487`. Il testimone `572` soddisfa equazione e bound; `573` con la correzione forzata fallisce.
Quindi 572 è il cutoff intero ottimale per i dati affini, non soltanto una maggiorazione comoda.

Una chiusura effettiva dell'orbita soddisfa gli stessi dati con `S=cycleOdds n k` e `C=cycleCorrection n k`, quindi
`n≤572`. `smallPeriod19_fin_certificate` valuta con `decide` ordinario tutti i casi `3≤n≤572`, `1≤k≤19`: 10.830
coppie. Non trova ritorni. Ne segue `n=1∨n=2` per ogni punto positivo con ritorno nel range, senza minimalità del
periodo.

`2^19<3^12` dà segno negativo alla forma associata a `12/19`; il controllo non sostituisce la scansione dell'orbita.
Il modello `(3,5,3,15)` soddisfa i dati affini ma `acceleratedOrbit 3 5=1`, con `S=2` e `C=5`: dati affini e parametri
effettivi non sono intercambiabili.

## 5. Cancellazione bit e compensazione

Per `n>0`, ogni passo pari riduce `Nat.size` di uno; ogni passo dispari la conserva oppure la aumenta di uno secondo
nonoverflow/overflow. Se `N` conta i nonoverflow dispari e `S` tutti i passi dispari, l'induzione dimostra

$$\operatorname{size}(T^k n)+k+N=\operatorname{size}n+2S.$$

Da `N≥0` segue il block bound. Se `2S<k`, cancellazione naturale dà `size(T^k n)<size n`; per monotonia di `Nat.size`
segue anche `T^k n<n`. Se nessun tempo positivo riduce la taglia, allora `k≤2S` e, più precisamente, `k+N≤2S`.

Con `k=E+S` e `S=O+N`, dove `E` conta i pari e `O` gli overflow dispari, la stessa disuguaglianza è `E≤O`. È una
condizione di compensazione sul prefisso. Il modello `2^(k+2)`, con etichette astratte `S=k,N=0`, soddisfa identità e
densità ma cresce sempre: le disuguaglianze non sono una prova di discesa.

## 6. Carry, discesa e Level 8

Carry richiede per ogni `n≥3` un `1≤k` con diminuzione di taglia o valore. La taglia implica il valore; a `n=2` si calcola
`T(2)=1`. Quindi Carry è equivalente alla discesa stretta positiva per ogni `n>1`.

Per boundedness si usa induzione forte: il caso `1` ha il ciclo limitato `1↔2`; per `n>1`, la coda dopo la discesa è
limitata per ipotesi induttiva e il prefisso finito dalla somma dei valori. Questo prova boundedness di ogni orbita
positiva.

Più direttamente, `reachesOne_of_strictDescent` dimostra l'arrivo a `1`: a `1` si usa tempo zero; a `n>1`, da `T^k n<n`
si applica l'induzione al valore positivo più piccolo e si concatenano i tempi con `Function.iterate_add_apply`. Quindi
Carry implica Level 8 senza usare cassetto o esclusione dei cicli.

Viceversa, da Level 8 ogni `n≥3` ha un tempo positivo di arrivo a `1` (tempo zero sarebbe `n=1`), e quel valore è minore
di `n`. Segue `CarryOverflowNonPersistence ↔ Level8`. Il principio Carry non è una versione più debole della conclusione.

Level 8 implica anche `OnlyTrivialPositiveCycles`: dato un periodo positivo `p` e un tempo `m` di arrivo a `1`, si riduce
`m` modulo `p`; il punto periodico diventa un iterate di `1`, i cui valori sono solo `1,2`.

## 7. Ponte e obblighi legacy

`PenultimateCollatzBridge K0 c kappa` contiene `baker_cycle_exclusion` e `carry_descent`. Il teorema
`level7_penultimate_implies_level8` proietta il secondo e applica la riduzione precedente. Il campo numerico Baker non è
usato.

`penultimateCollatzBridge_iff` dimostra

$$\mathrm{Bridge}\leftrightarrow\mathrm{EffectiveBakerLogLinearBound}\land\mathrm{Level8}:$$

in avanti si proietta Baker e si applica il teorema; all'indietro si converte Level 8 in Carry.

I cinque obblighi legacy sono tre esclusioni del vecchio Level 7 (small-height, convergente, non-convergente) e due
discese Lyapunov (nonoverflow, overflow). `legacyObligations_of_penultimate` usa Level 8 per le prime tre e la discesa
di Carry per le ultime due. Le premesse di frequenza e overflow possono essere ignorate. Non si deriva rigidità dei
prefissi: non serve su questa strada. Small-height è un bound su un valore dell'orbita, non sul periodo.

## 8. Confini finali

Il certificato `K0=19` è disponibile, ma non costruisce la minorazione numerica di Baker. La famiglia astratta non è un
ciclo effettivo. Il teorema a due campi è condizionato e la sua prova dipende da Carry, equivalente a Level 8. Pertanto
il modulo verifica l'architettura richiesta e, contemporaneamente, mostra che la pretesa di due principi minimali e
indipendenti non è soddisfatta. Non segue alcuna prova incondizionata di Collatz.
