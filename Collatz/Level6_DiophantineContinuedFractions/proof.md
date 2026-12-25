# Livello 6 — referto della formalizzazione

**Status: `PROVED #11`.** Il modulo autonomo del Livello 6 è integrato e verificato. Il gate conferma i risultati
dimostrati e la riduzione architetturale; **non è una prova incondizionata di Collatz**.

Il gate Siege restituisce:

```text
PROVED #11. The argument was checked by: lean, model.
  self: PASS: lettura della copia pulita, quantificatori, tutti i casi, soglie e confini condizionati; nessun gap trovato
  compute: PASS: 59879 assertion indipendenti su piccoli periodi, 2176 bilanci, 8191 parole, CF, potenze e contromodelli
  lean: PASS: build diretta senza warning, Collatz 8712 job, completa 8724 job, 334/334 report standard piu' un privato e tipi confrontati
  model: PASS: quattro direzioni finali Ultramath accettate dopo riesecuzione; gap inductive dell'audit corretto e verificato 334/334
```

La build diretta non produce diagnostici, `lake build Collatz` completa 8.712 job, `lake build` 8.724 job e tutti i
334 report pubblici usano soltanto `propext`, `Classical.choice`, `Quot.sound`. Il lemma privato è coperto dalla build.
Assembler, generatore assiomi/manifest e aggiornamento della tabella sono byte-idempotenti. I dettagli e la tabella
assiomatica completa sono in `VERIFICATION.md`; gli hash sono in `checks/SHA256SUMS`.

Ipotesi ancora aperte: rigidità dei prefissi finiti, esclusioni small-height/convergent/nonconvergent e i due rami
Lyapunov. Non si dimostra che queste proposizioni siano abitabili. Level 8 segue soltanto dagli input `h6` e `h7`.
L'esclusione dei piccoli periodi è limitata a `k≤12`; i test Python sono limitati agli intervalli dichiarati. Le fonti
consultate e i rispettivi confini sono elencati in `work/LiteratureApiAudit.md`: documentazione Mathlib locale,
Simons–de Weger (2005 e versione autore 1.44 del 2010) e Hercher v3 (2023). Non è rivendicata una riproduzione formale
integrale di quegli articoli.

Nessun controllo richiesto dal profilo Siege adottato è stato saltato: sono registrati `self`, `compute`, `lean` e
`model`. La lettura `self` non è indipendente; i quattro report finali Ultramath e gli otto report iniziali sono stati
accettati soltanto dopo riesecuzione personale. Il gap di copertura del generatore (`inductive CFPrefix`) è stato
corretto e ricontrollato prima del gate.

Segue la copia pulita dell'enunciato e dell'argomento controllato.

---

# Livello 6 — enunciato e argomento completo

## Enunciato verificato

Il modulo autonomo `CollatzContinuedFractions.lean`, con il solo `import Mathlib`, dimostra: il bound logaritmico
corretto con il fattore di correzione; due riduzioni al criterio di Legendre; il prefisso e le prime undici ridotte di
`log 2 / log 3`; l'esclusione dei ritorni positivi non banali di lunghezza al massimo dodici; il bilancio esatto dei
riporti `Nat.size`; l'ottimalità dei bound di correzione; e la riduzione condizionata
`level6_and_level7_implies_level8`.

Il modulo non costruisce abitanti della rigidità dei prefissi finiti, delle tre esclusioni di cicli o dei due rami
Lyapunov richiesti dal Livello 7. Non dimostra Collatz incondizionato e non esclude periodi maggiori di dodici.

## 1. Equazione del ciclo e stima logaritmica

Siano `k,n > 0`, `C ≥ 0` e

$$2^k n = 3^S n + C$$

in `ℤ`. Si pone `Λ = 2^k − 3^S > 0`, `Δ = k log 2 − S log 3` e `θ = log 2/log 3`. Dall'equazione segue
`3^S < 2^k`: la disuguaglianza larga viene da `C ≥ 0`, mentre l'uguaglianza delle potenze è impossibile per parità
quando `k > 0`. Inoltre

$$\frac{2^k}{3^S} = 1 + \frac{C}{n3^S}.$$

Poiché `log x < x−1` per `x > 0`, `x ≠ 1`, si ottiene

$$0 < Δ < \frac{C}{n3^S}.$$

La formula algebrica `logRatio_sub_slope` dà

$$θ-\frac{S}{k} = \frac{Δ}{k\log 3},$$

quindi, essendo il membro sinistro positivo,

$$\left|θ-\frac{S}{k}\right| <
  \frac{C}{(n3^S)(k\log 3)}.$$

Questo è `cycle_logRatio_error_int`. Il fattore `C` non viene sostituito da `1`.

## 2. Riduzione di Legendre

L'istanza installata di Mathlib è

```lean
Real.exists_convs_eq_rat {ξ : ℝ} {q : ℚ}
  (h : |ξ - (q : ℝ)| < 1 / (2 * (q.den : ℝ)^2)) :
  ∃ j, (GenContFract.of ξ).convs j = (q : ℝ)
```

Per `q = (S : ℚ)/(k : ℚ)`, `Rat.den_dvd` dà `q.den ∣ k`; con `k > 0` segue `q.den ≤ k`. Non è richiesta coprimalità.
Perciò l'errore al denominatore ridotto è maggiorato dal confronto al denominatore `k`.

Moltiplicando per denominatori positivi, se

$$2kC < n3^S\log 3,$$

allora il bound di §1 è minore di `1/(2k^2)`. Segue `cycle_exists_convs_int`. Poiché il bound di §1 è già stretto, per
il solo confronto con `1/(2k^2)` basta anche `2kC ≤ n3^S log 3`.

Se si dispone separatamente di `C ≤ 3^S`, il numeratore si maggiora con `1`; allora
`2k/log 3 < n` implica la soglia stretta precedente. Questo è `cycle_exists_convs_of_correction_le`, non un teorema
senza `hsmall`.

### Condizione dipendente soltanto dalle potenze

Sull'equazione esatta si ha `C = n(2^k−3^S)`. Sostituendo e cancellando `n > 0`, la variante non stretta della soglia
segue da

$$2k(2^k-3^S) \le 3^S\log 3.$$

Con le premesse esplicite di positività del gap e del relativo bound, questo prova
`cycle_exists_convs_of_power_threshold`. Nel wrapper il parametro pubblico `C : ℤ` è sollevato a `ℕ`: da `hpos` e
`herror`, e dalla positività di `n*k*3^S*log 3`, segue infatti `C > 0`. L'enunciato non cambia.

Il valore numerico della condizione è vero per `(S,k)=(5,8),(306,485),(15601,24727)` e falso per
`(0,1),(1,2),(41,65)`. Il test è sufficiente, non necessario: i tre insuccessi non sono teoremi di esclusione.

## 3. Limiti dei possibili rafforzamenti

Per l'orbita banale percorsa due volte si ha `(n,k,S,C)=(2,4,2,14)`, con `C>3^S`; per quella percorsa quattro volte,
`(1,8,4,175)`, con minimo globale `1`, `C>3^S` e `Δ>1`. Entrambe soddisfano l'equazione e il bound sharp del Livello 3.
Quindi né il bound né la minimalità implicano la stima con numeratore uno.

Il modello astratto `(n,k,S,C)=(12,5,3,60)` soddisfa l'equazione intera, il bound sharp, `3^S<2^k` e
`n>2k/log 3`, ma non la disuguaglianza di Legendre richiesta. Non è presentato come un nuovo ciclo di Collatz: è un
contromodello all'inferenza algebrica.

La stima classica per cicli con `m` minimi locali è `Δ<m/x_min`; il numeratore unitario richiede `m=1` o un altro dato.
Un arbitrario punto iniziale `n` non sostituisce `x_min`, e `m` non è il periodo né il numero di passi dispari.

## 4. Ridotte di `log 2/log 3`

Il prefisso `logPrefix` è

```text
[0,1,1,1,2,2,3,1,5,2,23].
```

La struttura `CFPrefix` impone che ogni valore sia il floor del residuo corrente e che il residuo successivo sia il
reciproco della parte frazionaria. `cfPrefix_of_between` riduce questa certificazione a confronti razionali. I bracket

$$3^{15601}<2^{24727},\qquad 2^{50508}<3^{31867}$$

sono deciduti dal kernel e producono un intervallo che certifica tutto il prefisso. `convergent_eq_cfValue` e
`convs_eq_cfValue` trasferiscono la valutazione a `GenContFract.of` e `convs`.

La ricorrenza dei convergenti dà, agli indici `0,…,10`,

```text
0/1, 1/1, 1/2, 2/3, 5/8, 12/19,
41/65, 53/84, 306/485, 665/1054, 15601/24727.
```

Le ridotte `0/1`, `1/2` e `41/65` sono certificate da questa valutazione diretta, benché non soddisfino il test
sufficiente di Legendre. Non viene usato `native_decide`.

## 5. Esclusione dei piccoli periodi

Per un'orbita accelerata positiva chiusa, `cycleOdds_pos_of_cycle` dà `S>0`, mentre `cycleOdds_le` dà `S≤k`. Il bound
sharp del Livello 3 è

$$n \le \frac{3^S2^{k-S}}{2^k-3^S}.$$

Per `1≤k≤12` e `1≤S≤k`, il massimo dei rapporti con denominatore positivo è `1944/13<150`, ottenuto a `(k,S)=(8,5)`.
La scansione finita degli esponenti in Lean dà quindi `n≤150`.

`smallPeriod_fin_certificate` usa `decide` ordinario sull'orbita effettiva per ogni `3≤n≤150`, `1≤k≤12`: 1.776 casi,
tutti con `acceleratedOrbit n k ≠ n`. Combinando il bound e il certificato, ogni ritorno positivo con `1≤k≤12` ha
`n<3`, cioè `n=1` oppure `n=2`. I testimoni `acceleratedOrbit 1 2 = 1` e `acceleratedOrbit 2 2 = 2` sono preservati.
Non si assume che il periodo sia minimale e non si conclude nulla per `k≥13`.

## 6. Bilancio esatto di `Nat.size`

Per `n>0`, il passo accelerato conserva la positività. A un passo pari, `2*T(n)=n` e
`size(T(n))+1=size(n)`. A un passo dispari, `2*T(n)=3n+1` e `n<T(n)<2^(size n+1)`, quindi la taglia è `size n` oppure
`size n+1`.

Per definizione, l'overflow è `2^(size n+1)≤3n+1`; in quel caso `2^(size n)≤T(n)` e la taglia aumenta di uno. Nel caso
complementare `3n+1<2^(size n+1)` si ha `T(n)<2^(size n)` e la taglia resta invariata.

Sia `S` il numero di passi dispari e `N` il numero di quelli senza overflow. Un'induzione sul prefisso dà

$$\operatorname{size}(T^k n)+k+N=\operatorname{size}(n)+2S.$$

Da `N≥0` segue il bound `size(T^k n)+k≤size n+2S`. Un'altra induzione mostra `N=0 ↔ AllOddOverflow`, da cui il caso di
uguaglianza. Con `NoOddOverflow`, ogni passo dispari contribuisce a `N`, quindi `N=S` e
`size(T^k n)+k=size n+S`.

Zero invalida il bound senza positività. Il primo passo a `n=1` è overflow con uguaglianza di soglia; i primi due passi
a `n=9` sono senza overflow. Il passo dispari a `n=3` confuta un'ipotesi globale di non-overflow.

## 7. Ottimalità della correzione

Per una parola Booleana `ω`, la correzione evolve con `c↦3c+2^i` su un bit dispari e resta invariata su un bit pari.
Per induzione si dimostrano

$$2^S(C+2^k)\le 3^S2^k,\qquad C+2^k\le 3^S2^{k-S}.$$

Nel passo dispari il primo membro è sei volte quello precedente. Nel passo pari, se `C>0`, il raddoppio di `2^k` lascia
uno scarto stretto; se `C=0`, tutti i bit precedenti sono pari. Ne segue che l'uguaglianza, in entrambe le forme, è
esattamente `OddSuffix`.

Per `d` bit pari seguiti da `r` bit dispari, un'induzione su `r` dà `S=r` e
`C+2^(d+r)=3^r2^d`: ogni coppia `(k,S)` con `S≤k` ha quindi un testimone di ottimalità. Il prefisso reale
`12→6→3→5→8` ha `C=20>9`, ma termina in `8`, non in `12`.

Sull'equazione chiusa, `Λn=C` e `C+2^k≤3^S2^(k-S)`. Conservando il termine `2^k` invece di cancellarlo si ottiene

$$n+\frac{2^k}{Λ}\le\frac{3^S2^{k-S}}{Λ},$$

che è `cycle_add_two_pow_div_gap_le_original_ratio`.

## 8. Chiusura condizionata Livello 6 + Livello 7 → Livello 8

`Level6_DiophantineContinuedFractionInput` contiene soltanto la condizione che, per ogni `n>1`, il `limsup` della
frequenza delle parità accelerate sia sotto `θ`.

`Level7_PenultimateBakerConvergentBridge H` contiene tre esclusioni e una struttura Lyapunov con due campi:

1. `SmallHeightResidualCycleExclusion`: copre un punto periodico positivo con qualche valore in avanti `≤H`;
2. `ConvergentCycleExclusion`: copre il caso non-small-height con qualche periodo positivo il cui rapporto `S/k` è una
   ridotta;
3. `NonconvergentResidualCycleExclusion`: copre il complementare non-convergente;
4. `nonoverflow_descent`: produce discesa positiva sotto `NoOddOverflowOrbit`;
5. `overflow_descent`: produce discesa positiva sotto la negazione di quella condizione.

La suddivisione small-height/convergente/non-convergente è esaustiva per costruzione e dà
`onlyTrivialPositiveCycles_of_level7`. La suddivisione overflow/non-overflow è anch'essa esaustiva e, usando la
rigidità del Livello 6, dà `strictDescent_of_level6_and_level7`.

Per induzione forte su `n`, la discesa a tempo positivo limita la coda tramite l'ipotesi induttiva; il prefisso finito
è limitato dalla somma dei suoi valori. Ogni orbita positiva è dunque limitata. Il principio del cassetto produce
`i<j` con iterati coincidenti, quindi un punto di periodo `j−i>0`. La positività si propaga a quel punto;
l'esclusione dei cicli lo identifica come `1` o `2`, e `T(2)=1`. Segue l'arrivo a `1`.

La conclusione è esattamente

```lean
∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1
```

sotto gli input `h6` e `h7`. Zero non è incluso perché la sua orbita resta zero. Non viene fornito alcun abitante degli
input aperti, né viene usata una vecchia esclusione completa dei cicli per rendere vacuo il nuovo ponte.
