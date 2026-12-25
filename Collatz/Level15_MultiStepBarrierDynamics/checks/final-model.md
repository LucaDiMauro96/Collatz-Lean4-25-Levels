# CHECK finale — lettura model della clean copy

PASS: nessun gap trovato nella clean copy `checks/final-proof.md`, confrontata con il modulo installato e con i rapporti A–H.

## Fedeltà degli enunciati

- Il goal letterale è una congiunzione ed è refutato da casi che soddisfano tutte le premesse: `n=2` per invarianza/calo 1, `(r,m)=(1,1)` per `+2`, `(n,e)=(2,1)` per la telescopia e `n=31` per `c=12`. Non si conclude che ogni parte del programma sia falsa.
- Le formule pari corrette richiedono positività solo dove `Nat.size 0=0` la rende necessaria. `n%4=0` conserva isole e dà calo 1; `n%4=2` rimuove un'isola e dà calo 2. La telescopia include `q%2`; la forma senza correzione equivale a quoziente pari.
- Il run dispari è `+1`, non `+2`, con `P=P(m-1)+2r+1`. La formula orbitale non richiede `Odd m`, ma la formula del potenziale la conserva per evitare l'anomalia da zero.
- `blockPotentialChange` è una differenza in `Int`. La soglia contiene `2r+e+1+(q%2)`. I 16 residui classificano divisibilità, non il segno; tutti e tre i segni sono certificati per ciascun residuo, quindi non viene inventata una partizione inesistente.
- La traslazione delle barriere è un'equivalenza per ogni `n`; gli zeri oltre il MSB spiegano perché la divisibilità non sia necessaria. Persistenza/monotonia non vengono affermate.
- `DropWithin` esprime il testimone positivo e il bound. `finite_c13` copre `Finset.Icc 3 65535` con 256 chunk ordinati. `finite_c13_isLeast` usa `c≤12 → k≤60≤61`, senza importare la minimalità CSV nel kernel.
- Le due interfacce di drift sono distinte. Il potenziale Level 12 è `α*size+β*popCount`; `27→31` blocca solo il riuso dello stesso testimone. Il documento non afferma una non-implicazione globale più forte, né un'implicazione fra i predicati non dimostrata.

## Controlli incrociati

Le dipendenze `Nat.testBit`, iterate, divisione con resto e cast `Int` sono usate con le premesse corrette. Gli otto componenti accettati sono inclusi nel main con hash riproducibile. Non risultano assiomi non standard, ipotesi `[H]` nascoste, drift globale o Collatz incondizionato. Il limite `3≤n<65536` non viene promosso a `∀n≥3`.

La lettura è del coordinatore, non del membro H che ha assemblato il modulo; non è una riscrittura della prova da parte dello stesso autore.
