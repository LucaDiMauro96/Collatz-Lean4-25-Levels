# Lettura `self` della copia pulita — Livello 8

## Esito

**PASS: nessun gap trovato in `checks/8-proof.md`.** Lettura dell'autore/integratore, non indipendente.

## Controlli effettuati

- La mappa standard è `collatzStep` del Livello 1 con nome `standardStep`; i tempi `m=0`, `n=1`, `n=2` e zero sono
  trattati separatamente. La vista inversa richiede disparità nel ramo intermedio, essenziale per il dimezzamento.
- Carry non è chiamato parziale: l'equivalenza con l'arrivo a `1` è esplicita. Boundedness da sola non viene detta
  sufficiente; il cassetto usa determinismo e positività, e il periodo non deve essere minimale.
- `BoxPointwise` non viene interpretato come un input modale aggiuntivo: è `∀n,0<n→P n`.
- Il cutoff 572 non viene scambiato con il precedente 582, né con un'esclusione per ogni periodo. `S=1` conserva
  `(1,2,0)` e `(2,2,1)`; il rafforzamento `n=1` richiede il punto iniziale dispari.
- L'algebra sharp è `(n+1)(A-B)=C+(A-B)≤B(Q-1)`, non una copia con due correzioni. Il confronto è sullo stesso
  `ResidualLargeCycleData`, con `19<k` e `S≠1`.
- La forma legacy di Lyapunov mantiene `HasOddFrequencyLimSupBelow n thetaCrit`; `DiophantineFinitePrefixRigidity`
  non viene derivata da Baker. Si dichiara che rigidità+Lyapunov bastano da sole, quindi Baker/Sharp sono ridondanti
  nella chiusura combinata ma usati per l'esclusione autonoma via Baker.
- La vecchia interfaccia `StrictDescent` diretto è ritratta nel ledger, non presentata come equivalente alla forma
  legacy.
- `DeltaZFC_Collatz_Hierarchy` è un `Type` con proof term e un testimone `Coherent2AdicInt`; nessun campo aperto è
  abitato. Non contiene una prova incondizionata della congettura.

La fedeltà è rispetto a `problem.md` e ai tipi effettivamente compilati. Le fonti bibliografiche non sono trattate come
prove formali aggiuntive.
