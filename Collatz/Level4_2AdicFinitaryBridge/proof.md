# Livello 4 — referto della dimostrazione

**Status: `PROVED #23`.** Il ponte 2-adico/finitario e la chiusura condizionata al Livello 5 sono formalizzati e
verificati. **Non è provata la congettura di Collatz in modo incondizionato:** restano le ipotesi esplicite
`FinitaryCarryObstruction`, `DiophantineFinitePrefixRigidity` e `LyapunovDescentHypothesis`.

La forte ostruzione è quantificata sui finitari **positivi**. Il precedente claim `#8` è stato ritirato perché il
dominio con zero incluso era insoddisfabile: `nontrivialPeriodic_zero` dimostra il periodo positivo di zero e
`all_finitary_cycle_exclusion_false` confuta la vecchia formulazione. La restrizione elimina quella contraddizione,
ma non dimostra che la forte ipotesi positiva sia abitabile.

Il gate Siege restituisce esattamente:

```text
PROVED #23. The argument was checked by: lean, model.
```

Sono inoltre registrati un controllo `self` e uno `compute`. La build diretta è senza warning, `lake build Collatz`
completa 8710 job, la build completa 8722 job e i 386 report assiomatici pubblici contengono soltanto `propext`,
`Classical.choice`, `Quot.sound`. I dettagli riproducibili sono in `VERIFICATION.md`.

Controlli non rivendicati: i wrapper finali non hanno ricevuto una seconda lettura indipendente completa dopo
l'integrazione; sono coperti dal kernel e dalla lettura `self`. I test esaustivi sono limitati agli intervalli
dichiarati. Non sono state consultate nuove fonti esterne in questa integrazione.

Segue la copia pulita dell'enunciato e dell'argomento controllato.

---

# Livello 4: enunciato e argomento completo

## Enunciato verificato

Nel modulo autonomo `Collatz2AdicFinitaryBridge.lean`, con il solo `import Mathlib`, si costruiscono:

1. la torre proiettiva `ZMod (2^k)` e il residuo di Eulero–Lagarias;
2. il tipo degli interi 2-adici coerenti, l'immagine iniettiva dei naturali e la dinamica accelerata;
3. la caratterizzazione finitaria mediante stabilizzazione e l'equivalenza delle due modalità positive;
4. lo stato coerente di una parola periodica, l'equazione globale del ciclo e il criterio di divisibilità;
5. la semantica binaria finitaria, con frequenza e `liminf` distinti dalla rigidità basata su `limsup`;
6. la chiusura condizionata al Livello 5.

L'ultimo enunciato non è Collatz incondizionato. Per ogni ipotesi `hF : FinitaryCarryObstruction`,
`hR : DiophantineFinitePrefixRigidity` e `hD : LyapunovDescentHypothesis`, il teorema
`collatz_global_convergence_of_finitary_rigidity` conclude che ogni naturale positivo raggiunge `1`.

## 1. Residuo di Eulero–Lagarias

Per una parola `w`, siano `S = wordOdds w k` e `C = wordCorrection w k`, con la ricorrenza cronologica
`C' = 3C + 2^k` su un bit dispari e `C' = C` su uno pari. L'identità del prefisso è

$$2^k T^k(n) = 3^S n + C.$$

La biiezione fra prefissi di parità e classi modulo `2^k` dà esistenza e unicità del rappresentante.
Si definisce

$$e_k(w) = -C(3^S)^{-1} \quad \text{in } ZMod(2^k).$$

`3` è coprimo con ogni potenza di `2`; dunque ogni sua potenza è un'unità, anche nel caso degenere `k = 0`.
Da `2^k = 0` nell'anello dei residui segue `3^S e_k(w) + C = 0`. L'unicità del prefisso prova anche
la compatibilità di ogni proiezione da livello `k` a livello `l ≤ k`.

Le dichiarazioni `eulerLagariasResidue_formula`, `proj2Adic_eulerLagariasResidue` e
`isCoherent2AdicFamily_eulerLagariasResidue` contengono queste conclusioni. `parityState` raccoglie la
famiglia in un unico stato coerente. Su una parola effettivamente generata da un'orbita naturale,
`eulerLagariasResidue_parityVector` e `parityState_parityVector` identificano lo stato con `natTo2Adic n`.
`parityState_shift_parityVector` collega lo shift della parola al primo passo coerente.

## 2. Interi coerenti, naturali e dinamica

`Coherent2AdicInt` contiene una famiglia `z.residue k : ZMod (2^k)` e tutte le uguaglianze di proiezione
per `k ≤ l`; non si usa una coerenza soltanto adiacente o a un livello scelto.

Per l'iniettività di `natTo2Adic`, dati `m,n`, si sceglie `k = m+n+1`. Il modulo `2^k` è maggiore di entrambi,
quindi i rappresentanti minimi dei due cast sono proprio `m` e `n`.

Il passo `twoAdicStep` decide la parità dal residuo modulo `2` e usa il rappresentante al livello `k+1`
per costruire quello al livello `k`. La divisibilità per due è ereditata per proiezione; la congruenza
dimezzata conserva la coerenza. `twoAdicStep_natTo2Adic` e `twoAdicOrbit_natTo2Adic` specializzano la
costruzione alla dinamica naturale.

Per la caratterizzazione finitaria si assume

$$\exists L,\ \forall k \ge L,\quad (z_k).val = (z_L).val.$$

Il candidato è `n = (z_L).val`. Per ogni `k ≥ L`, `n < 2^L ≤ 2^k`, quindi il cast di `n` al livello `k`
ha rappresentante minimo `n` e coincide con `z_k`. Il lemma `eq_natTo2Adic_of_residue_tail` recupera i
livelli inferiori proiettando dal livello `max k L`: qui si usa tutta la coerenza, non un confronto a una
sola scala. La direzione inversa sceglie `L = n+1` e usa `n+1 < 2^(n+1)`.

`isFinitaryProgram_iff_exists_nat` dimostra l'equivalenza. La variante positiva esclude esattamente lo zero;
`boxFinitary_iff_boxPointwise` è quindi una riformulazione sull'immagine naturale, non un trasferimento da
`BoxAsDyadic`.

## 3. Stato periodico e cicli effettivi

Per `w : Fin k → Bool`, l'iterazione affine razionale soddisfa

$$2^k\,\operatorname{affineRun}(w,z) = 3^S z + C.$$

Se `Λ = 2^k - 3^S`, un punto fisso intero soddisfa `Λz = C`; viceversa questa equazione forza il punto fisso.
Ne segue, anche per la parola vuota,

$$(\exists z \in \mathbb Z,\ \operatorname{affineRun}(w,z)=z) \iff \Lambda \mid C.$$

Per `k > 0`, `Λ` è dispari e quindi un'unità in ogni `ZMod (2^L)`. Il residuo `periodicResidue = Λ⁻¹C`
soddisfa `Λz_L = C`; la coerenza discendente si dimostra cancellando l'unità, senza pretendere che l'inverso
arbitrario venga preservato da ogni mappa. `periodicState` raccoglie questi residui e
`periodic_cycle_equation` esprime l'equazione nello stato coerente intero.

Il ponte inverso usa lo stesso testimone `z`: se tutti i cast di `z` coincidono con i residui canonici, ogni
potenza di due divide `C - Λz`. Se la differenza fosse non nulla, la sua `natAbs` sarebbe un numero positivo
`N` divisibile per `2^N`, in contraddizione con `N < 2^N`. Quindi `C = Λz`.

Un punto affine con estremi interi realizza anche le parità effettive. Se un ramo prescritto contraddice la
parità, il risultato ha numeratore dispari e denominatore pari non nullo; entrambi i rami successivi
conservano questa forma, che è incompatibile con un endpoint intero. Segue
`affine_fixed_iff_integer_cycle_and_parity` e poi la versione naturale.

Per la positività si richiedono esplicitamente `0 < Λ` e `0 < S`: la correzione è positiva quando esiste un
bit dispari. `exists_pos_nat_periodicState_iff_lambda_dvd` e
`exists_pos_nat_periodicState_iff_exists_pos_nat_cycle_with_parity` sono le conclusioni finali. Il residuo
periodico non viene identificato con `parityState` di una parola infinita arbitraria.

## 4. Semantica binaria finitaria

`binaryBits z j` è `Nat.testBit (z.residue (j+1)).val j`. Sul naturale `n`, il rappresentante è
`n mod 2^(j+1)`, il cui bit `j` è esattamente `n.testBit j`. Prendere invece il residuo modulo due avrebbe
restituito sempre il bit zero. La parità dell'orbita accelerata è un osservabile diverso: a tempo due, da `1`,
essa è `true`, mentre `Nat.testBit 1 2 = false`.

Un programma finitario ha supporto binario finito. Il numeratore delle frequenze è infine costante e il suo
rapporto con `N` tende a zero. Per questo `tendsto_parityFrequency_of_finitary`,
`liminf_parityFrequency_of_finitary` e `not_isErgodicTypical_of_finitary` sono dimostrati, non assunti.
Poiché `log 2 / log 3 > 0`, anche `not_highOddFrequency_of_finitary` segue.

La forte `FinitaryCarryObstruction` è definita sui programmi finitari **positivi** e contiene inoltre
l'esclusione dei cicli coerenti non banali. Essa resta un'ipotesi esplicita;
`finitaryCarryObstruction_iff_cycleExclusion` chiarisce che, sui programmi finitari positivi, la sola parte non
già dimostrata è l'esclusione dei cicli. Il dominio positivo è indispensabile: `nontrivialPeriodic_zero` dimostra
che zero ha periodo positivo `1` ed è diverso dai due punti naturali consentiti. Una versione della forte
ostruzione su tutti i finitari, zero incluso, sarebbe falsa e renderebbe vacua la chiusura. Non viene invece
dimostrato che la forte ipotesi positiva sia abitabile: essa resta un'assunzione della chiusura. La debole
incompatibilità supporto-finito/frequenza
`1/2` nel componente `CollatzLevel4Finitary` non viene scambiata per questa ipotesi forte.

## 5. Chiusura condizionata

Da `hF`, ogni naturale positivo finitario non ha un periodo positivo non banale. La restrizione di
`twoAdicOrbit` all'immagine naturale e l'iniettività trasferiscono questa conclusione ai punti periodici
positivi della mappa accelerata: restano soltanto `1` e `2`.

`hR` fornisce, per ogni `n > 1`, frequenza superiore delle parità inferiore a `log 2 / log 3`.
Separatamente, `hD` trasforma questa frequenza in una discesa stretta a un tempo positivo. L'induzione ben
fondata produce una coppia di tempi con discesa e quindi una limitazione uniforme dell'orbita.

Un'orbita naturale limitata ha due tempi uguali; dopo un prefisso incontra quindi un punto periodico positivo.
La classificazione precedente lo riduce a `1` oppure `2`; nel secondo caso un ulteriore passo dà `1`.
Questo è l'argomento di `reachesOne_of_rigidity_and_lyapunov_and_cycles`, composto con il ciclo escluso da `hF`
in `collatz_global_convergence_of_finitary_rigidity` e nella forma modale
`boxFinitary_reachesOne_of_finitary_rigidity`.

Le tre ipotesi restano visibili nel tipo del teorema. Nessuna di esse viene dimostrata dal modulo.

## 6. Casi limite e confutazioni incluse

Il modulo verifica anche:

- `nontrivialPeriodic_zero` confuta l'esclusione dei cicli su tutti i finitari; il dominio positivo della forte
  ipotesi non è opzionale;
- in `ZMod 1` ogni confronto a un solo livello è banale, quindi un test finitario esistenziale a un livello è
  insufficiente;
- la parola dispari di lunghezza uno ha `Λ = -1` e punto fisso `-1`, non positivo;
- `k = 3`, `S = 1`, `C = 1` dà `Λ = 5` e stato `1/5`: `Λ > 0` non implica integralità;
- le parole `(true,false)` e `(false,true)` danno rispettivamente i cicli naturali `1` e `2`;
- la dinamica successore ha frequenza `1/2 < log 2 / log 3`, nessun ciclo positivo e nessuna discesa: la
  frequenza bassa non sostituisce `LyapunovDescentHypothesis`;
- `n ≠ 2` ha densità diadiaca asintotica uno ma non vale puntualmente, quindi non esiste l'inversa modale
  universale;
- il map `zeroCollapseStep` mostra che la positività dell'orbita è indispensabile nel lemma deterministico.
