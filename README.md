# Collatz-Lean4-25-Levels

- **Autore:** Luca Di Mauro
- **Linguaggio:** Lean 4 / Mathlib
- **Ambito:** formalizzazione machine-checked, nella disciplina ZFC adottata dal progetto, di una torre di riduzioni della congettura di Collatz articolata in 25 livelli.

## Stato del progetto

Il repository contiene esclusivamente la formalizzazione Collatz: i sorgenti Lean dei Livelli 1–25, i documenti di dimostrazione, gli script di lavoro e le evidenze di verifica. I moduli sono distribuiti senza `sorry`; gli audit inclusi nei singoli livelli riportano soltanto gli assiomi standard `propext`, `Classical.choice` e `Quot.sound`, senza assiomi specifici del progetto.

L'etichetta **[P]** indica un risultato dimostrato nel codice. Le frontiere ancora aperte sono indicate come **OPEN** e non vengono trasformate implicitamente in teoremi.

> **Limite matematico essenziale:** la torre produce una riduzione condizionata della congettura di Collatz. Non contiene né dichiara una dimostrazione incondizionata della congettura.

## Risultati formalizzati [P]: panoramica dei 25 livelli

| Livello | Risultati [P] e contenuto verificato |
|---|---|
| 1 — Terras Density | Prefissi di parità, classi modulo $2^k$, misure di Bernoulli e riduzioni di densità di Terras. |
| 2 — Sublinear Entropy | Entropia binaria, code binomiali, stime sublineari e decadimento di Korec. |
| 3 — Diophantine Rigidity | Equazioni dei cicli, correzioni affine e rigidità diofantea condizionata. |
| 4 — 2-adic Finitary Bridge | Stati 2-adici e ponti finitari fra dinamica e rappresentazioni diadiche. |
| 5 — Frontier Architecture | Architettura costruttiva delle riduzioni e separazione esplicita delle frontiere. |
| 6 — Continued Fractions | Correzione di ciclo, frazioni continue e analisi dei piccoli periodi. |
| 7 — Penultimate Bridge | Limitazioni di periodo e ponte penultimo verso le condizioni globali. |
| 8 — Master / Bit-Run Sieve | Architettura maestra, corse di bit e setacci finiti certificati. |
| 9 — Residue Sieve 256 | Analisi delle classi eccezionali su 256 stati e certificati di setaccio. |
| 10 — Survivor Tree 16 | Albero dei sopravvissuti a 16 passi e certificati di discesa. |
| 11 — Adaptive Sieve | Setacci adattivi, bilanciamento dei bit e confutazione della finestra lineare storicamente considerata. |
| 12 — Bit Entropy Potential | Potenziale binario, stime entropiche e drift formulato condizionatamente. |
| 13 — Cycle Exclusion | Equazioni di ciclo, vincoli aritmetici ed esclusione di casi finiti. |
| 14 — Carry Barrier Isolation | Isolamento delle barriere di riporto e analisi delle isole dinamiche. |
| 15 — Multi-Step Barrier Dynamics | Dinamiche multi-passo, barriere e certificati finiti di contrazione. |
| 16 — Island / Zero Compensation | Compensazione fra isole e zeri e relativi invarianti formali. |
| 17 — Non-Descent Rigidity | Identità affine, parole di parità modulo $2^k$ e rigidità della prima discesa. |
| 18 — Transfer Operator | Preimmagini, dualità e proprietà di mixing per i casi $K=4,6$. |
| 19 — Weighted Transfer | Funzione generatrice, stime di Chernoff, approssimazione di rango uno e contrazione. |
| 20 — Finite Support Truncation | Troncamento a supporto finito, anelli, parole quasi-ribelli e controesempio minimale. |
| 21 — Minimal Counterexample Bridge | Ricostruzione di Gauss, divergenza dei conteggi dispari e implicazioni NonTrapping. |
| 22 — Contradiction Closure | Dicotomia del controesempio minimale, doppia eliminazione e chiusura condizionata. |
| 23 — Eliminate Oscillating Branch | Formula di Eulero, code pari, soglie critiche e motore ciclotomico. |
| 24 — Cyclotomic Gauss–Euler Assault | Ordine massimo, leggi Gauss-snoc, suffissi all-true e fuga uniforme dalle fasce. |
| 25 — Gauss Finite Support Closure | Coerenza dei prefissi, fuga dei suffissi, rigidità periodica ed equivalenza FSNT dinamica. |

Ogni riga riassume il contenuto effettivamente documentato nel rispettivo livello; eventuali refutazioni e condizioni residue restano parte del risultato formale e sono descritte nei README locali.

## Chiusura condizionata del Livello 25

Il teorema `collatz_master_theorem_25` nel namespace `CollatzGaussClosure` ha la forma:

$$
\text{FiniteSupportNonTrappingDynamic}\to
\text{NoCompensatedDropWindow}\to
\forall n\ge 1,\ \mathrm{ReachesOne}(n).
$$

Anche `no_minimalCounterexample_25` utilizza le stesse due premesse esplicite.

### Ipotesi residue

1. **`FiniteSupportNonTrappingDynamic`** — frontiera dinamica di non-intrappolamento a supporto finito. Il Livello 25 dimostra `[P]` la sua equivalenza con la formulazione FSNT del Livello 24, ma non dimostra incondizionatamente nessuna delle due formulazioni.
2. **`NoCompensatedDropWindow`** — frontiera che esclude la compensazione della finestra di discesa richiesta dal ponte finale. Resta una premessa aperta del teorema maestro.

Di conseguenza, l'implicazione e l'assenza condizionata di un controesempio minimale sono risultati `[P]`; la verità incondizionata delle due premesse resta **OPEN**.

## Struttura del repository

```text
Collatz/
├── Audit/
├── Level1_TerrasDensity/
├── Level2_SublinearEntropy/
├── ...
└── Level25_GaussFiniteSupportClosure/
    ├── CollatzGaussClosure.lean
    ├── README.md
    ├── VERIFICATION.md
    ├── proof.md
    ├── checks/
    └── work/
```

`Collatz/Audit/` conserva copie di provenienza di audit trasversali già disponibili nei singoli livelli; il log di errore del coordinatore è escluso. Le verifiche canoniche restano quelle documentate nei `checks/` dei livelli.

In generale, ogni livello conserva il modulo Lean principale, la documentazione matematica, le verifiche e i file di lavoro necessari alla riproduzione. Le cartelle `checks/` contengono, secondo il livello, log di build, enunciati chiave, rapporti `#print axioms`, audit, certificati finiti e manifest SHA-256.

## Build

Prerequisiti: il toolchain indicato in `lean-toolchain` e una distribuzione Mathlib compatibile con `lake-manifest.json`.

```bash
lake build Collatz
```

Per elaborare direttamente il modulo conclusivo:

```bash
lake env lean Collatz/Level25_GaussFiniteSupportClosure/CollatzGaussClosure.lean
```

Il `lakefile.toml` pubblicato usa il percorso Mathlib `/opt/mathlib` dell'ambiente di sviluppo originale. Su un'altra installazione è necessario adattare la voce `[[require]]` al percorso Mathlib locale, senza modificare le radici dei moduli.

## Verifica e riproducibilità

Le evidenze non sono concentrate in file temporanei nella root: restano accanto al livello che le ha prodotte. I punti di ingresso sono `VERIFICATION.md`, `proof.md` e `checks/` di ciascuna directory. I log e i manifest inclusi costituiscono lo storico delle verifiche effettuate; una nuova verifica deve essere eseguita sul toolchain e sulla dipendenza Mathlib indicati.

## Licenza e citazione

Il codice è distribuito secondo i termini di [`LICENSE`](LICENSE). Per citare il progetto si può usare [`CITATION.cff`](CITATION.cff) oppure il seguente riferimento:

> Luca Di Mauro, *Collatz-Lean4-25-Levels: A Machine-Checked Reduction of the Collatz Conjecture in Lean 4*, https://github.com/LucaDiMauro96/Collatz-Lean4-25-Levels.
