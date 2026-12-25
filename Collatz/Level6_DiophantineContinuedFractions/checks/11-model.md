# Revisione da altri modelli — Livello 6

## Esito

**PASS: nessun gap matematico riproducibile nella versione finale integrata.** Quattro direzioni indipendenti dello
swarm finale `smxxj0q36` sono state accettate dopo lettura dei file citati e riesecuzione personale dei controlli.
Il modello dei membri era `moonshotai/kimi-k3.1-pro`, con massimo reasoning effort, 120 step per membro e limite di
120 minuti. Lo swarm è terminato **solved** con quattro soluzioni accettate.

Snapshot identico per tutti i report: 3.245 righe, SHA-256
`bf9fe86f73522130ed30b76be9b146dd7e534bd7b05609310018e48c0ab8ed1b`.

## Direzioni e verifica personale

| Membro | Direzione | Esito e controllo rieseguito dal coordinatore |
|---|---|---|
| m1 | Architettura Level 7/8 | `architecture_audit.lean` con `-DwarningAsError=true`, exit `0`; verificati cinque input, suddivisioni esaustive, assenza di full-cycle nel Livello 6 e condizionalità di Level 8 |
| m2 | Interfacce correction/Legendre | `AuditedSnapshot.lean`, exit `0`; verificati `q.den≤k`, soglie strict/non-strict, numerator-one condizionato e composizione end-to-end del nuovo alias |
| m3 | Integrazione/release | `audit-full.lean`, exit `0`; parsing personale di 334/334 report distinti, incluso `CFPrefix`, soltanto assiomi standard |
| m4 | CF, piccoli periodi, correzione, bit balance | `Audit.lean` e `independent_checks.py`, entrambi exit `0`; verificati kernel checks, parole, bilanci e piccoli periodi |

I report completi sono in `.ultramath/smxxj0q36/m1/architecture_report.md`,
`.ultramath/smxxj0q36/m2/audit-report.md`, `.ultramath/smxxj0q36/m3/audit-report.md` e
`.ultramath/smxxj0q36/m4/AUDIT.md`.

## Gap di copertura trovato e chiuso

Il report m3 includeva 334 dichiarazioni pubbliche, mentre il primo manifest del coordinatore ne includeva 333. Il
confronto meccanico ha identificato l'unica mancanza: `CollatzLevel6.CFPrefix`, dichiarato con `inductive`, tipo che
il regex di `work/generate_axioms.py` non riconosceva.

Il generatore è stato corretto aggiungendo `inductive`; generazione, Lean e `check_axioms.py` sono stati rieseguiti:

```text
PASS: 334/334 named public declaration reports
PASS: only standard axioms: Classical.choice, Quot.sound, propext
PASS: 1 private declarations also checked by the module build
```

`VERIFICATION.md` ora contiene tutte le 334 righe. Non era un gap della prova matematica, ma un gap del processo di
audit; non è stato nascosto né ignorato.

## Controlli matematici specifici

- **m1:** `SmallHeightPeriodicPoint` è un bound su un valore dell'orbita, non sul periodo; il nuovo Livello 6 contiene
  solo rigidità. Le esclusioni small/convergent/nonconvergent e i due rami overflow non sono resi vacui da vecchi
  risultati. `nonoverflowLyapunovInput_of_full` conserva la premessa più forte. Zero e `n=3` delimitano il dominio.
- **m2:** il denominatore ridotto divide `k`; la soglia non stretta basta perché `herror` è stretto. Il wrapper ricava
  `C>0` dalle premesse prima del `lift`, senza aggiungere ipotesi. Nessun percorso deriva numerator-one dalla sola
  minimalità.
- **m4:** gli indici CF partono da zero e il bracket superiore non è inserito come ridotta extra. Le ricorrenze generiche
  di parità/correzione specializzano quelle dell'orbita reale. Il certificato small-period è stato rieseguito in forma
  anonima con `decide`; nessuna conclusione per `k≥13`.
- **m3:** due esecuzioni indipendenti dell'assembler riproducono byte per byte il modulo; l'alias power-only è stato
  istanziato a `(S,k,n,C)=(5,8,1,13)`, esercitando l'intera catena dalle ipotesi al convergente.

## Contributi precedenti

Gli otto report dello swarm iniziale `smxxhkmxc`, anch'esso **solved**, erano già stati accettati dopo ricompilazione
personale con `-DwarningAsError=true`. Essi hanno fornito le componenti matematiche, i contromodelli e l'audit primario;
il secondo swarm ha controllato la loro effettiva integrazione nel modulo finale.

## Limiti della revisione

Gli audit sono indipendenti per direzione ma non dimostrano che gli input aperti Level 6/7 siano soddisfabili. Non
cercano una prova incondizionata di Collatz e non estendono i risultati finiti oltre i range dichiarati. La lettura
`self` dei wrapper del coordinatore resta distinta da questa revisione esterna.
