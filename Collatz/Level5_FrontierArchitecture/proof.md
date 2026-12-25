# Livello 5 — referto della riduzione

**Status: `PROVED #11`.** Il modulo autonomo del Livello 5 e la sua roadmap sono completi e verificati. Il gate
conferma le riduzioni architetturali; **non è una prova incondizionata di Collatz**.

Il gate Siege restituisce:

```text
PROVED #11. The argument was checked by: lean, model.
```

Sono registrati anche `self` e `compute`. La build diretta è senza warning, `lake build Collatz` completa 8711 job,
la build completa 8723 job e 345/345 report pubblici usano soltanto `propext`, `Classical.choice`, `Quot.sound`.
I dettagli e la tabella assiomatica completa sono in `VERIFICATION.md`.

Ipotesi ancora aperte: rigidità dei prefissi finiti, Lyapunov ed esclusione dei cicli non banali. Non si dimostra
che queste proposizioni siano abitabili. I wrapper scritti dal coordinatore non hanno una seconda revisione
indipendente completa; sono coperti dal kernel, dalla lettura `self` e dall'audit incrociato. I test numerici sono
limitati agli intervalli dichiarati. Le limitazioni d'accesso alla letteratura sono in `SOURCE_AUDIT.md` §8.

Segue la copia pulita dell'enunciato e dell'argomento controllato.

---

# Livello 5: enunciato e argomento completo

## Enunciato verificato

Il modulo autonomo `CollatzFrontierReduction.lean`, con il solo `import Mathlib`, dimostra riduzioni esatte fra
limitatezza, supporto binario e stabilizzazione coerente; dinamica puntuale di `Nat.size`; un cassetto finitario
costruttivo; equivalenze fra le nuove interfacce di frontiera; e la riduzione condizionata `level6_implies_level7`.

Il modulo non costruisce alcun abitante di `DiophantineFinitePrefixRigidity`, `LyapunovDescentHypothesis`,
`OnlyTrivialPositiveCycles acceleratedStep` o `Level6`. Non dimostra Collatz incondizionato.

## 1. Dinamica della lunghezza binaria

Si pone `bitLength = Nat.size`, con `Nat.size_le : size x ≤ L ↔ x < 2^L`.

Per `n` pari, `2 * acceleratedStep n = n`. Se `n > 0`, il quoziente è positivo e `Nat.size_shiftLeft` dà
`size n = size (n/2) + 1`, quindi `size (acceleratedStep n) = size n - 1`. Il caso `n = 0` è separato e usa la
sottrazione naturale troncata.

Per `n` dispari positivo, `2 * acceleratedStep n = 3*n+1` e `n < acceleratedStep n`. Da `n < 2^(size n)` segue
`acceleratedStep n < 2^(size n+1)`, quindi la nuova taglia è fra `size n` e `size n+1`. Applicando `Nat.lt_size`
alla disuguaglianza `2^(size n) ≤ acceleratedStep n`, si ottiene l'equivalenza di overflow con
`2^(size n+1) ≤ 3*n+1`; la non-overflow è la negazione stretta. I test `0,1,3,5,9` coprono zero, i confini di
uguaglianza e il non-overflow.

## 2. Finestre finite e cassetto costruttivo

Per un singolo naturale, `Nat.size_le` e `Nat.lt_pow_two_of_testBit` danno

$$x<2^L \iff \operatorname{Nat.size}(x)\le L
  \iff \forall j\ge L,\ \operatorname{Nat.testBit}(x,j)=false.$$

Uniformizzando sull'orbita si ottengono `PowerBounded`, `SizeBounded` e `FiniteBitSupport`. Da `OrbitBounded`
con bound `B` si sceglie `L = B+1 < 2^(B+1)`; inversa si usa `2^L` come bound ordinario.

Per il cassetto si definisce `f : Fin (2^L+1) → Fin (2^L)` usando il bound stretto su ogni iterato. Per cardinalità
esistono `i ≠ j` con lo stesso valore. Ordinando gli indici si ottiene `i < j ≤ 2^L`. Con `p = j-i`, l'identità
`T^(j-i)(T^i n) = T^j n = T^i n` dà `0 < p` e `i+p ≤ 2^L`. Il bound stretto è essenziale: `cappedSucc` mostra che
`≤ 2^L` permette `2^L+1` valori distinti.

## 3. Stabilizzazione coerente

`Coherent2AdicInt` usa tutte le proiezioni discendenti. Su `natTo2Adic x`, il valore al livello `k` è `x % 2^k`.
Se `x < 2^L`, ogni livello `k ≥ L` ha lo stesso valore `x`. Viceversa, dalla stabilizzazione al livello
`Nat.size x`, il valore di sinistra è `x`, mentre a destra `x % 2^L < 2^L`; se `2^L ≤ x` si ha una contraddizione.
Quindi

$$\operatorname{StabilizesFrom}(\operatorname{natTo2Adic}(x),L)
  \iff x<2^L.$$

Conseguenze: ogni naturale è finitario; boundedness dell'orbita, stabilizzazione uniforme dei bit alti e supporto
finito sono equivalenti. La stabilizzazione da sola non determina un rango uniforme.

## 4. Riduzione A: rigidità, carry raffinato e Lyapunov

`DiophantineFinitePrefixRigidity` richiede, per ogni `n > 1`, `limsup` della frequenza delle parità accelerate
sotto `log 2 / log 3`. `LyapunovDescentHypothesis` trasforma quella premessa in discesa a tempo `N ≥ 1`.

`RefinedFinitaryCarryObstruction` contiene esattamente la stessa condizione di rigidità e l'esclusione dei cicli
positivi. Quindi `refinedCarry_iff_rigidity_and_cycles` è un'equivalenza, non un'inferenza dal vecchio binary
carry. `RefinedCarryLyapunovInput ↔ Level6` combina la raffinata con Lyapunov.

La distinzione è obbligatoria: `oddStep` ha frequenza binaria ordinaria zero ed esclusione vacua dei cicli, ma
frequenza accelerata `1`; `skipTwo` mostra che binary-low non dà accelerated-low. Il successor e `doubleShift`
mostrano che bassa frequenza e cicli banali non implicano discesa; in particolare l'intera interfaccia raffinata
generica non fornisce Lyapunov. La sequenza raw alternata ha `liminf = 0` e `limsup = 1`, quindi non esiste una
riduzione `liminf`-low → `limsup`-low. Le sue medie di Cesàro tendono comunque a `1/2`.

## 5. Riduzione B: componenti periodica e aperiodica

`PeriodicFinitaryObstruction` quantifica sulle immagini naturali finitarie positive. Poiché ogni naturale è
finitario, è esattamente `OnlyTrivialPositiveCycles`. `AperiodicHighTailObstruction` è la condizione accelerata
in `limsup`. Il teorema `refinedCarry_iff_periodic_and_aperiodic` è la loro decomposizione congiunta.

Per i dati affini, `periodicAffineMap_fixed_iff_cycleEquation` deriva

$$\operatorname{periodicAffineMap}(k,S,C,q)=q
  \iff (2^k-3^S)q=C$$

in `ℚ`, senza sottrazione naturale. La versione naturale positiva richiede `0 < Λ` e `0 < C`; in `positivePeriodicData`
anche periodo e conteggio dispari sono espliciti. I controesempi `1/5` e `-1` mostrano che razionalità e positività
della correzione non bastano. Un candidato affine non è un ciclo reale senza naturalità e realizzazione della parità.

`no_heightFreeRank` considera correzioni arbitrarie: a `(k,S)=(3,1)` si sceglie `n=2^(rank 3 1)` e `C=Λn`,
contro la stabilizzazione al rango proposto. Non esclude il `Finset.sup` per una famiglia finita e non elimina la
necessità di un height bound. `stableFrom_of_height_bound` mostra che `n < 2^L` è esattamente il dato sufficiente.

## 6. Chiusura Livello 6 → Livello 7

`Level6` ha tre campi aperti: `finitePrefixRigidity`, `positiveCycleExclusion`, `lyapunovDescent`.
`Level7` è `∀ n, 1 ≤ n → ∃ m, acceleratedOrbit n m = 1`.

Rigidità alimenta Lyapunov e produce discesa a tempo positivo. Per induzione forte su `n`, se `T^k(n)<n`, la coda
a partire da `T^k(n)` è limitata per ipotesi induttiva e il prefisso finito è limitato dalla somma dei suoi valori.
Questo prova boundedness di ogni orbita positiva.

Un'orbita limitata ha due indici coincidenti e quindi incontra un punto di periodo positivo. La positività si
propaga a tutte le iterate, permettendo di applicare l'esclusione dei cicli: il punto è `1` o `2`. Nel secondo caso
`T(2)=1`. Segue `level6_implies_level7`. Il dominio `1 ≤ n` è necessario, perché zero è fisso e non raggiunge `1`.

`RefinedCarryLyapunovInput ↔ Level6` dà la forma equivalente con la raffinata. L'equivalenza
`reachesOne_iff_bounded_and_cycles` ha anche una conversa: convergenza implica Lyapunov perché per `n>1` il tempo
di arrivo a `1` è positivo, e implica cicli banali perché un punto periodico che raggiunge `1` giace sull'orbita
`1 ↔ 2`. Non implica rigidità e non è un modo circolare di provare convergenza.

## 7. Confini bibliografici e roadmap

Terras e Korec sono risultati di densità naturale, Tao di densità logaritmica; nessuno fornisce il pacchetto
puntuale richiesto. Lagarias su `ℤ₂` non trasferisce la conclusione agli interi, che hanno misura 2-adica zero.
Steiner e Simons–de Weger escludono classi strutturate di cicli, non tutti i cicli; `m` conta minimi locali, non
periodo o `S`. Baker/Rhin dà un lato della disuguaglianza, non il reverse correction bound per lo stesso testimone.

La roadmap operativa usa il bound di blocco `L' ≤ L+2S-k` soltanto come maggiorazione da unire all'identità
affine, e distingue il gap logaritmico `Δ` dal denominatore intero `Λ`. I nodi Baker/exclusion, Lyapunov e
finite-prefix rigidity restano [H]; `level6_implies_level7` è già [C] nel modulo.
