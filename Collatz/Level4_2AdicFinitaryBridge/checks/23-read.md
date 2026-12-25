# Controllo di lettura del claim #23

Tipo: `self` (lettura del coordinatore che ha integrato la prova; non indipendente).

## Riparazione del gap del claim #8

La versione ritirata quantificava la forte ostruzione su tutti i finitari. Il nuovo argomento quantifica sia
`FinitaryCarryObstruction` sia `FinitaryCycleExclusion` su `IsPositiveFinitaryProgram`. Ho verificato il punto in
cui il teorema di chiusura usa l'ipotesi: il testimone `x` soddisfa `hx.1 : 0 < x`, quindi la premessa positiva è
scaricata senza aggiungere assunzioni. `nontrivialPeriodic_zero` e `all_finitary_cycle_exclusion_false`
confermano che la precedente formulazione era insoddisfabile. La contraddizione identificata è rimossa, ma non viene dimostrato che la forte ipotesi positiva sia abitabile.

## Corrispondenza dell'enunciato

Ho letto soltanto la copia pulita `checks/8-proof.md` e l'ho confrontata con `problem.md` e con i tipi
elaborati nel modulo. Il claim è il ponte del Livello 4 e una chiusura **condizionata**, non Collatz
incondizionato. Le ipotesi `hF`, `hR`, `hD` sono argomenti espliciti del teorema finale e non sono nascoste in
strutture o istanze.

## Quantificatori e testimoni

- La coerenza è per ogni `k ≤ l`, incluso `k = 0`; non è esistenziale.
- La caratterizzazione finitaria costruisce un solo candidato `(z.residue L).val` e usa tutta la coda e tutte le
  proiezioni per i livelli inferiori.
- Il ponte periodico inverso mantiene lo stesso `z : ℤ` in tutte le classi di resto e nella conclusione affine.
- Le equivalenze positive richiedono `0 < k`, `0 < Λ`, `0 < S`; il criterio affine intero generale include anche
  la parola vuota, dove `Λ = C = 0`.
- `BoxFinitary` esclude l'immagine di zero, come `BoxPointwise` richiede `0 < n`.
- `FinitaryCarryObstruction` usa `liminf`; `DiophantineFinitePrefixRigidity` usa `limsup`. Non viene affermata
  alcuna implicazione fra le due nozioni.

## Casi

1. `k = 0` e `ZMod 1`: trattati per subsingleton e senza un'istanza falsa di anello non banale.
2. `S = 0`: correzione nulla e punto zero; non viene affermata positività.
3. `S = 1`: i due esempi positivi `(1,2,0)` e `(2,2,1)` sono distinti; il test dispari seleziona solo il primo.
   Il caso `k = 1`, `Λ = -1`, `z = -1` impedisce di cancellare `0 < Λ`.
4. `Λ > 0` senza divisibilità: `1/5` mostra che lo stato razionale non è necessariamente naturale.
5. Orbita nulla o collasso a zero: la positività in avanti è una premessa del lemma bounded-to-reaches-one;
   zero ha periodo `1` e non deve rientrare nella forte ostruzione sui programmi positivi.
6. Punto periodico uguale a `2`: il passo supplementare `2 ↦ 1` è trattato esplicitamente.
7. Parità accelerata e cifre binarie: il controesempio a tempo due da `1` ne impedisce l'identificazione.

## Risultati citati e possibili sovrastime

La biiezione dei prefissi, l'unitarietà di potenze dispari, `N < 2^N`, la forma dispari/pari dei denominatori,
il passaggio da frequenza finita zero al `liminf` e il lemma dell'orbita limitata sono stati confrontati con le
dichiarazioni Lean effettive. Non si usa una prova del teorema puntuale di Lyapunov: resta `hD`. Non si usa
l'implicazione `BoxAsDyadic → BoxPointwise`, confutata nel modulo. Non si dichiara provata la forte
`FinitaryCarryObstruction`.

La conclusione non risolve la congettura di Collatz; se la leggesse in quel modo, il controesempio successore e
le tre ipotesi residue mostrerebbero immediatamente il punto di rottura. Non ho trovato un gap nella copia
pulita nei casi e nelle dipendenze elencati. La verifica kernel e quella computazionale sono registrate
separatamente.
