# Collatz — Livello 4: ponte 2-adico e finitario

Modulo autonomo Lean 4/Mathlib per il ponte 2-adico, la caratterizzazione finitaria, i cicli razionali e la
chiusura **condizionata** al Livello 5. Le fonti dei Livelli 1–3 non sono state modificate.

**Non è una prova incondizionata della congettura di Collatz.** La convergenza globale richiede ancora tre
ipotesi esplicite: `FinitaryCarryObstruction`, `DiophantineFinitePrefixRigidity` e
`LyapunovDescentHypothesis`.

## File principali

- `Collatz2AdicFinitaryBridge.lean`: il modulo completo, con il solo `import Mathlib`.
- `proof.md`: stato Siege, argomento e limiti del risultato.
- `VERIFICATION.md`: comandi, esiti, assiomi, test e hash.
- `checks/23-proof.md`: copia pulita dell'intero argomento usata per il controllo.
- `checks/Axioms.lean`: 386 controlli `#print axioms` generati dalle dichiarazioni pubbliche nominate.
- `checks/EdgeCases.lean`: test kernel per `S = 0,1`, `ZMod 1` e distinzione fra i due tipi di parità.
- `work/assemble.py`, `work/Integration.txt`: sorgenti riproducibili dell'assemblaggio.

## Risultati principali

### Aritmetica proiettiva [P]

`eulerLagariasResidue` è `-C(3^S)⁻¹` in `ZMod (2^k)`. Il modulo contiene la formula chiusa, l'unicità del
prefisso, tutte le proiezioni discendenti e il caso degenere `ZMod 1`.

`Coherent2AdicInt` richiede coerenza per ogni `k ≤ l`. Sono dimostrati l'iniezione di `ℕ`, la restrizione della
dinamica accelerata all'immagine naturale e la caratterizzazione finitaria mediante stabilizzazione dei
rappresentanti minimi. Il candidato è `(z.residue L).val`; i livelli inferiori si recuperano con tutta la
coerenza proiettiva.

### Ponte periodico [P]

Per una parola finita, `periodicState` usa il residuo `Λ⁻¹C`, con `Λ = 2^k-3^S`, e soddisfa `Λz = C` a ogni
livello. Un intero ha tutti i residui canonici se e solo se `Λ ∣ C`; il ponte usa lo stesso testimone intero e
tutte le potenze di due.

Un punto fisso affine intero realizza le parità effettive: una diramazione sbagliata crea una forma con
numeratore dispari e denominatore pari che non può più terminare in un intero. Con `0 < Λ` e `0 < S` espliciti,
la divisibilità caratterizza sia l'appartenenza positiva all'immagine naturale sia un ciclo accelerato positivo
con la parola prescritta.

`parityState` e `periodicState` restano distinti: nessuna periodicità arbitraria viene inventata per identificarli.

### Semantica finitaria [P/H]

`binaryBits z j = Nat.testBit (z.residue (j+1)).val j`. Non è la parità dell'orbita accelerata e non è il residuo
modulo due. Sui programmi finitari la frequenza binaria e il suo `liminf` sono zero; la tipicità a frequenza
`1/2` è quindi esclusa.

La forte `FinitaryCarryObstruction`, definita sui finitari **positivi** e contenente anche l'esclusione dei cicli
non banali, rimane un'ipotesi [H]. Il teorema `nontrivialPeriodic_zero` mostra perché il dominio con zero incluso
sarebbe insoddisfabile. `BoxFinitary ↔ BoxPointwise` segue soltanto dalla caratterizzazione naturale con zero escluso;
non è un'inversa di `BoxAsDyadic`.

### Chiusura al Livello 5 [C]

Il teorema `collatz_global_convergence_of_finitary_rigidity` combina:

1. esclusione dei cicli non banali da `FinitaryCarryObstruction`;
2. rigidità dei prefissi finiti e frequenza bassa;
3. discesa effettiva fornita separatamente da `LyapunovDescentHypothesis`;
4. boundedness, ripetizione dell'orbita e riduzione al ciclo `1 ↔ 2`.

Le tre ipotesi restano visibili nel tipo del teorema e non sono dimostrate dal modulo.

## Verifica rapida

Dalla radice del repository:

```bash
lake env lean Collatz/Level4_2AdicFinitaryBridge/Collatz2AdicFinitaryBridge.lean
lake build Collatz
lake build
lake env lean Collatz/Level4_2AdicFinitaryBridge/checks/Axioms.lean
lake env lean Collatz/Level4_2AdicFinitaryBridge/checks/EdgeCases.lean
python3 Collatz/Level4_2AdicFinitaryBridge/work/check_axioms.py
python3 Collatz/Level4_2AdicFinitaryBridge/work/finite_tests.py
python3 .skill/siege-workflow/scripts/ledger.py gate Collatz/Level4_2AdicFinitaryBridge
```

Esiti registrati: build diretta senza warning, `Collatz` **8710 job**, build completa **8722 job**, assiomi
**386/386** soltanto fra `propext`, `Classical.choice`, `Quot.sound`, test finiti tutti `PASS` e gate
**PROVED #23**.

Per rigenerare il modulo e l'audit:

```bash
python3 Collatz/Level4_2AdicFinitaryBridge/work/assemble.py
python3 Collatz/Level4_2AdicFinitaryBridge/work/generate_axioms.py
```
