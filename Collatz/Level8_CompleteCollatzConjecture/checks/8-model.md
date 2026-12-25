# Revisione da altri modelli — Livello 8

## Esito

**PASS: nessun gap matematico o di release riproducibile nella versione finale.** Lo swarm `smxxv8nyy`, otto membri
`moonshotai/kimi-k3.1-pro`, è terminato **solved** con otto soluzioni accettate dopo riesecuzione personale.
Il modulo verificato ha SHA-256 `a14cff6a4f1366c7234bee98d7dd618f2767e7173ed64a1d45d19159b9f4ef51`.

## Audit accettati

| Membro | Direzione | Controllo personale del coordinatore |
|---|---|---|
| m7 | Large-cycle analytics | `AnalyticAudit.lean`: definizioni e tutti i casi residui, contraddizione e forza logica del confronto |
| m6 | Legacy/frontier | `FrontierAudit.lean`: rigidità/frequenza legacy, adapter, nessun abitante aperto |
| m5 | Clock e aritmetica | `MasterAudit.lean` e `independent_checks.py`: clock, bounded/cycles, finite/S=1 e 3.131 casi affini |
| m1 | Kernel trust boundary | `source_scan.py`, `environment_audit.lean`, `recursion_helpers_audit.lean`: 3.663 costanti e zero dipendenze non standard |
| m4 | Helper matematici | `helper_checks.py`: parity, tails, affine words, correction, bit balance, CF e denominatori |
| m8 | Provenance | Gap reale: mancavano `proof.md` e `checks/SHA256SUMS`; corretti e validati prima del gate |
| m2 | Release integrata | `release_checks.py`, `AuditAxioms.lean`, `AuditStatements.lean`, `AuditEnvironment.lean`: 1.878 report pubblici + 3.663 costanti |
| m3 | API/regressione | `api-signatures.lean`, `no-autoimplicit.lean`, tutti i test `TYPEHASH`: log byte-identici agli originali |

## Risultati specifici

- **Large-cycle:** lower, upper e confronto usano lo stesso dato effettivo. Fissato il tail, la SharpComparison è
  equivalente all'assenza del residuo: resta un input aperto, non un teorema nascosto.
- **Legacy:** `LyapunovFrontier` contiene esattamente rigidità e Lyapunov con la premessa di frequenza. Rigidità +
  Lyapunov bastano da sole; Baker/Sharp sono ridondanti solo nella chiusura combinata.
- **Clock e finite:** la conversa standard usa lo stato intermedio con disparità. Il certificato `Fin 573 × Fin 20`
  non usa assiomi. `S=1` conserva entrambi i rappresentanti e non si estende oltre il suo caso.
- **Trust boundary:** nessun token proibito/metaprogramming, 28 `_unsafe_rec` generati dal compilatore con originali
  safe corrispondenti e nessuna dipendenza safe da essi. L'unione assiomatica è esattamente `{propext,
  Classical.choice, Quot.sound}`.
- **Release:** riassemblaggio byte-identico, tutte le 1.878 firme `#print axioms` e 3.663 costanti, incluse private,
  generated, `simp` e apostrofi. Nessuna dichiarazione incondizionata della conclusione canonica.
- **API:** 1.703 tipi pubblici sorgente più 58 del core Level 3 senza differenze. Le differenze in `.eq_def`,
  `._proof_N` e `.match_N` sono riuso di helper del compilatore, non cambi di enunciato. Tutti i log ripetuti sono
  byte-identici agli originali.

## Gap trovati e chiusi

- La prima interfaccia Lyapunov eliminava la premessa di frequenza: è stata **retratta** e sostituita con la coppia
  legacy rigidity + Lyapunov. La voce #4 del ledger non è più in forza.
- Il confronto large-cycle è stato ristretto a `S≠1`, lasciando `S=1` al teorema già dimostrato.
- `proof.md` e `checks/SHA256SUMS` erano assenti durante l'audit di provenance: sono stati creati e verificati prima
  del gate.
- Per i Livelli 1–3 non ci sono manifest storici indipendenti. Questo è esplicitamente documentato; per i Livelli
  4–7 i manifest passano tutti.

## Contributi precedenti

Lo swarm iniziale `smxxtzvq7`, anch'esso **solved** con sei soluzioni accettate e due direzioni abbandonate, ha fornito
clock, master equivalences, finite arithmetic, `Coherent2AdicInt`, BoxPointwise/vacuity e il componente condizionale
legacy. Anche quei file e gli scratch cross-check sono stati ricompilati personalmente.

## Limiti

Gli audit non provano Baker, SharpComparison, rigidità, Lyapunov o Collatz. Non mostrano che i principi siano
necessari o indipendenti: rigidità + Lyapunov e Carry sono già sufficienti per la conclusione. I test numerici restano
finiti e non sostituiscono il kernel. La mancanza di storia Git impedisce una prova storica di assenza di modifiche;
le prove di assemblaggio e tipo sono verificate contro i sorgenti correnti.
