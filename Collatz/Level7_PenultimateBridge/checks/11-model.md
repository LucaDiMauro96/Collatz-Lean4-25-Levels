# Revisione da altri modelli — Livello 7

## Esito

**PASS: nessun gap matematico riproducibile nel modulo integrato.** Lo swarm finale `smxxm2pte`, tre membri
`moonshotai/kimi-k3.1-pro`, è terminato **solved** con tre soluzioni accettate dopo riesecuzione personale. Il target
è sempre il file di 2.322 righe con SHA-256
`5ca410dae9d1253e61324f89b9cd1c617484ee0ff1aeedae05c90c49f9811264`.

## Audit finale integrato

| Membro | Scope | Controllo personale del coordinatore |
|---|---|---|
| m1 | Statement/release/assiomi | `AuditAxioms.lean`: confronto esatto con il manifest, 182/182 teoremi, solo assiomi standard |
| m2 | Aritmetica, calcolo, adapter | `AdapterAudit.lean`: riprove `funext/rfl`, trasporti non circolari, certificato senza assiomi |
| m3 | Logica/architettura | `Audit.lean` e `CrossLevel.lean`: chiusura, obblighi legacy ed equivalenza con le interfacce effettive del Livello 6 |

### Gap di processo trovato e corretto

Il primo report m1 dichiarava 168 teoremi coperti, contro 182 nel manifest. Il confronto ha isolato esattamente 14
`@[simp] theorem` omessi dall'estrattore. Il report è stato **respinto** con l'elenco dei nomi. La seconda versione ha
rigenerato il file con 182 comandi `#print axioms`; il coordinatore ha rieseguito Lean e confrontato insiemi, duplicati,
mancanze ed extra: **182/182**, nessun assioma non standard.

Non era un errore delle prove, ma una copertura incompleta dell'audit. Non è stato ignorato né nascosto.

### Logica e architettura (m3)

- `level7_penultimate_implies_level8` usa solo `carry_descent`; `penultimateCollatzBridge_iff` rende il pacchetto
  equivalente a Baker ∧ Level 8. Non esiste una lettura come due principi indipendenti più deboli.
- `SmallHeightPeriodicPoint` limita un valore dell'orbita, non il periodo. `ClosedPeriodRatio` e
  `ConvergentPeriodicPoint` condividono `n,k,S` effettivi.
- Le tre esclusioni e le due discese hanno il corretto ordine di quantificazione. `legacy_to_old` e `legacy_of_old`
  verificano l'equivalenza con i tipi effettivi del Livello 6, inclusi odd count e medie di Cesàro.
- Baker-based full-cycle construction richiede anche `LargePositiveCycleExclusion`; nessuna prova base-Baker-alone è
  presente.

### Adapter e calcolo (m2)

- Passo: `funext n; rfl`; orbita: unfold delle iterate e sola riscrittura del passo; odd count: induzione strutturale.
- Block bound e balance trasportano esattamente i teoremi già dimostrati, senza rafforzamenti.
- `smallPeriod19_fin_certificate` usa `Fin 573 × Fin 20` e non ha assiomi. La scansione indipendente conferma 10.830
  casi e il range non viene esteso.

### Statement/release (m1)

- Solo `import Mathlib`, `warningAsError`, nessun costrutto vietato dopo comment stripping.
- `EffectiveBakerLogLinearBound` e `EffectiveBakerLogLinearTail` restano distinti; la famiglia generale usa
  `kappa : ℕ`, senza spacciarla per un teorema a esponente reale o un'orbita effettiva.
- `SameWitnessComparison` richiede il confronto sullo stesso dato; non viene abitato.
- `finitePositiveCycleExclusion_19` conserva `0<n`, `0<k`, `k≤19`.

## Contributi precedenti

Lo swarm iniziale `smxxkpnol`, otto membri, è anch'esso **solved**. Tutti i report sono stati accettati dopo
ricompilazione personale: bound sharp, famiglia infinita, cutoff 572, Carry, architettura, API, fonti e audit
avversariale. Gli script Python indipendenti dei membri sono stati rieseguiti; la suite project-owned aggiunge 15.299
assertion.

## Limiti della revisione

Gli audit non costruiscono i due input aperti, non provano che Baker escluda i cicli senza confronto e non mostrano che
i principi siano indipendenti. Anzi verificano le equivalenze che lo impediscono. Non rivendicano periodi oltre 19 o
riproduzioni formali complete delle fonti esterne. La lettura `self` degli adapter/documenti resta distinta dagli audit
appena descritti.
