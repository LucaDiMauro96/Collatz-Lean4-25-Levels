# Status

**PROVED #33. The argument was checked by: lean, model.** Anche il controllo indipendente `compute` è PASS. La build diretta, `lake build Collatz` e `lake build` completano senza errori o warning; tutti i 187 rapporti pubblici contengono soltanto `propext`, `Classical.choice`, `Quot.sound`.

Il modulo non dimostra Collatz e non abita `BitPotentialDriftHypothesis`. La proposizione `LinearBitWindowCollatzConjecture`, lungi dall'essere una frontiera aperta, è **refutata in ZFC** da `n = 27`; il certificato richiesto con `c = 12` è quindi impossibile. Tutti gli enunciati consegnati distinguono risultati incondizionati `[P]`, conseguenze condizionate `[C]` e controesempi `[X]`.

# Livello 12 — Dimostrazione del potenziale binario

## 1. Peso di Hamming e passi pari

La toolchain Lean 4.33.1/Mathlib installata non dichiara `Nat.popCount`; il modulo fornisce quindi la definizione esplicita

```lean
def Nat.popCount (n : ℕ) : ℕ := n.bits.count true
```

dove `Nat.bits` è la rappresentazione binaria canonica, dal bit meno significativo. Da `Nat.bits_append_bit` seguono le ricorrenze per `2n` e `2n+1`, mentre `Nat.size_eq_bits_len` e `List.count_le_length` danno `Nat.popCount n ≤ Nat.size n`.

Se `Even n`, il passo accelerato è `n/2`. La moltiplicazione per due non cambia il numero di bit 1; perciò

$$Nat.popCount(acceleratedStep(n)) = Nat.popCount(n).$$

Questo è un teorema incondizionato `[P]`, non una stima statistica. Gli zeri finali vengono rimossi, non gli uni.

Definiamo `zeroBits n := Nat.size n - Nat.popCount n`. Se `2 ≤ n` ed `Even n`, la dimezzatura positiva riduce `Nat.size` esattamente di uno e lascia `Nat.popCount` invariato. Quindi

$$zeroBits(acceleratedStep(n)) + 1 = zeroBits(n).$$

L'ipotesi `2 ≤ n` è necessaria: a zero il decremento è falso. Anche la disuguaglianza di blocco richiede `0 < n`; il controesempio a zero è già visibile a `k = 1`.

## 2. Run pari iniziali e valutazione 2-adica

Per `n > 0`, `padicValNat 2 n` è il numero esatto di zeri finali. Se `n = 2^r m`, per `k ≤ r` vale

$$acceleratedOrbit(n,k) = 2^{r-k}m.$$

Gli stati con `k < r` sono pari e, se `m` è il massimo divisore dispari di `n`, lo stato al tempo `r` è dispari. Ne segue l'equivalenza: un run pari iniziale che termina in uno stato dispari ha lunghezza `r` se e solo se `r = padicValNat 2 n`.

Le identità di taglia e peso danno inoltre

$$padicValNat(2,n) \le zeroBits(n) < Nat.size(n).$$

A `n = 1` il run è vuoto e la disuguaglianza stretta vale; a `n = 0` l'orbita è identicamente zero e la valutazione predefinita non rappresenta un run finito. Il caso zero è quindi separato esplicitamente.

## 3. Collasso dei run di bit 1

Supponiamo `Odd m`, `1 ≤ r` e `n+1 = 2^r m`. La formula intermedia, dimostrata per induzione su `i ≤ r`, è

$$acceleratedOrbit(n,i) = 3^i 2^{r-i}m - 1.$$

Prima del tempo `r` il prefattore è pari, quindi lo stato è `2C-1`, dispari. Il passo successivo è `3C-1`. Al tempo `r` si ottiene

$$acceleratedOrbit(n,r) = 3^r m - 1,$$

che è pari perché `3^r m` è dispari. Questo è il contenuto esatto del teorema `trailing_one_block`.

Per ogni `m > 0`, le rappresentazioni binarie certificano

$$Nat.popCount(n) = Nat.popCount(m-1)+r,$$

$$Nat.size(n) = Nat.size(m-1)+r,$$

$$zeroBits(n) = zeroBits(m-1),$$

e quindi, per ogni `α,β`,

$$bitPotential(α,β,n) = bitPotential(α,β,m-1)+(α+β)r.$$

Le quattro interfacce `initial_trailing_one_variation_r1`–`_r4` specializzano queste formule.

### Variazione esplicita per `r = 1,2,3,4`

Il collasso dei bit bassi non impedisce ai riporti di cambiare il peso globale. Le righe kernel seguenti mostrano i valori effettivi, senza inventare una legge uniforme:

| `r` | `m` | `n = 2^r m-1` | endpoint `3^r m-1` | size iniziale→finale | popCount iniziale→finale | potenziale `(2,1)` |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 43 | 85 | 128 | 7→8 | 4→1 | 18→17 |
| 2 | 171 | 683 | 1538 | 10→11 | 6→3 | 26→25 |
| 3 | 95 | 759 | 2564 | 10→12 | 8→3 | 28→27 |
| 4 | 607 | 9711 | 49166 | 14→16 | 10→5 | 38→37 |

Le formule input sono verificate anche separatamente su `m-1 = 42,170,94,606`. Per `m = 1`, invece, il potenziale cresce: `3→5`, `6→9`, `9→13`, `12→16` per `r = 1,2,3,4`.

In particolare, per nessun `r ∈ {1,2,3,4}` esiste una costante `d` tale che, per ogni `m` dispari,

$$zeroBits(3^r m-1) = zeroBits(m-1)+d.$$

Bastano `m = 1` e `m = 3`: i valori richiesti sono rispettivamente `(1,2)`, `(3,1)`, `(2,4)`, `(5,2)` per `r = 1,2,3,4`. Il teorema descrive quindi un collasso locale esatto, non una falsa conservazione del peso globale.

## 4. Bilancio a blocchi

Per un ingresso positivo, un passo pari toglie un bit di taglia e un passo dispari ne aggiunge al massimo uno. L'induzione sull'orbita prova

$$Nat.size(acceleratedOrbit(n,k))+k \le Nat.size(n)+2S_k,$$

dove `S_k = cycleOdds n k`. Poiché `zeroBits + popCount = size`, questo è esattamente

$$zeroBits(T^kn)+popCount(T^kn)+k \le zeroBits(n)+popCount(n)+2S_k.$$

La positività è indispensabile, ed è parte dell'enunciato, non un'assunzione nascosta. Il nuovo teorema `zeroBits_orbit_block_le_iff_size_orbit_add_k_le` dimostra inoltre l'equivalenza puntuale fra le due disuguaglianze senza richiedere positività: trasportare la forma non aggiunge contenuto indipendente sui bit nulli.

## 5. Perché il certificato `c = 12` è falso

Il calcolo ordinario del kernel dà

$$acceleratedOrbit(27,70)=1,\qquad cycleOdds(27,70)=41,$$

e al tempo 71 dà stato 2 e 42 dispari. Il controllo finito copre ogni `k < 70` e mostra `k ≤ 2S_k`. Per ogni `j ≥ 0`, l'induzione `orbit_27_tail` certifica

$$T^{70+2j}(27)=1,\quad S_{70+2j}=41+j,$$

$$T^{71+2j}(27)=2,\quad S_{71+2j}=42+j.$$

Ai due tempi il margine `2S_k-k` è rispettivamente 12 e 13. Dunque per **ogni** `k` vale `k ≤ 2*cycleOdds 27 k`: non esiste alcun `GoodTime 27 k`.

Poiché `Nat.size 27 = 5`, la finestra richiesta `12*size` si ferma a 60, ma la refutazione non dipende da quel limite. Il teorema `no_goodTime_27` esclude ogni tempo, `bitWindow_12_16384_false` refuta il certificato numerico richiesto e `not_linearBitWindowCollatzConjecture` refuta la proposizione globale.

Il piccolo sviluppo eseguibile conserva anche la parte positiva valida: sei chunk da quattro input certificano il bound `c = 12` per `3 ≤ n < 27`. Scanner, test rapido, completezza della ricerca e minimalità del primo testimone sono provati per induzione.

L'audit CSV indipendente copre tutti i 16.381 input: 14.753 hanno un primo testimone prima di arrivare a 1 e 1.628 non ne hanno alcuno nemmeno dopo. Il massimo rapporto fra i successi è `65/14`; sugli input senza testimone il rapporto non è finito. Questo è un ricalcolo numerico, non una classificazione Lean riga per riga.

## 6. Potenziale e drift

Il potenziale è

$$bitPotential(α,β,n)=α\,Nat.size(n)+β\,Nat.popCount(n),$$

con `α,β ≥ 1` nella proposizione di drift. La precedente implicazione `LinearBitWindowCollatzConjecture → BitPotentialDriftHypothesis` era valida solo per esplosione ed è stata rimossa. Il drift resta una frontiera condizionale aperta, non abitata e non dedotta dalla finestra falsa.

L'audit mostra perché una tale riduzione non segua facilmente:

- `3(s-1) < 2s` equivale a `s < 3`, non a `4 ≤ s`;
- a `850`, tempo 3, si hanno sia `2S < k` sia calo di size, ma popCount cresce da 5 a 7 e il potenziale `(2,1)` resta 25;
- a `19`, tempo 8, e a `35`, tempo 3, il potenziale cala senza che size o valore calino allo stesso tempo.

La conseguenza dal drift è invece non vacua. Supponiamo `BitPotentialDriftHypothesis`: esistono `α,β,c ≥ 1` e, per ogni `n ≥ 3`, un tempo positivo `k ≤ c*size(n)` con stretta discesa del potenziale.

Procediamo per induzione ben fondata su `bitPotential α β n`:

1. `n = 1` è già risolto al tempo zero; `n = 2` arriva a 1 in un passo.
2. Se il valore raggiunto `x = T^k n` è 1 o 2, la chiusura è immediata.
3. Altrimenti `x > 0` e il suo potenziale è strettamente minore. L'ipotesi induttiva dà `T^j x = 1`; per `acceleratedOrbit_add`, al tempo `k+j` si ottiene 1.

Non si usa alcuna monotonia numerica del potenziale. Questo prova `[C]` la convergenza accelerata. La simulazione in cui un passo pari costa un passo ordinario e uno dispari ne costa due dà `[C]` la convergenza standard.

Infine, l'arrivo a 1 da `n ≥ 3` ha tempo positivo ed è una discesa numerica. Quindi la convergenza accelerata implica `CarryOverflowNonPersistence`; non si deduce Carry dal testimone originario di drift. I teoremi finali sono `acceleratedCollatzConjecture_of_bitPotentialDrift`, `standardCollatzConjecture_of_bitPotentialDrift` e `carryOverflowNonPersistence_of_bitPotentialDrift`.

## 7. Limiti esatti del risultato

- `[P]` Hamming, zeroBits, run pari, trailing-one e refutazione di 27 sono incondizionati in ZFC.
- `[C]` tutte le convergenze e Carry hanno `BitPotentialDriftHypothesis` come premessa esplicita.
- `[H]` il drift non viene abitato; resta una condizione da stabilire, con l'ulteriore vincolo lineare su `k`.
- `[X]` la finestra lineare letterale è falsa e non viene rinominata o modificata per recuperare un enunciato più comodo.
- Non viene affermata alcuna dimostrazione incondizionata di Collatz.
