# Verifica del Livello 4

## Esito

**Modulo integrato compilato e gate Siege `PROVED #23`.** Il risultato è il ponte del Livello 4 con chiusura
condizionata; non è una dimostrazione incondizionata di Collatz. Le fonti dei Livelli 1–3 non sono state
modificate.

Toolchain: Lean `4.33.1` (`leanprover/lean4:v4.33.1`), Mathlib del progetto. Il modulo ha il solo `import Mathlib`.

SHA-256 del modulo verificato:

```text
c9ece36bc8248c1304bd920fa4132b16cc3c290c46742a9f5bf5f31338e92556  Collatz2AdicFinitaryBridge.lean
```

Gli hash dei sorgenti e dei test sono anche in `checks/SHA256SUMS`.

## 1. Compilazione

Comandi eseguiti dalla radice del repository:

| Comando | Esito | Log |
|---|---:|---|
| `lake env lean Collatz/Level4_2AdicFinitaryBridge/Collatz2AdicFinitaryBridge.lean` | `0`, log vuoto | `checks/build-final.log` |
| `lake build Collatz` | `0`, **8710 job** | `checks/lake-collatz-final.log` |
| `lake build` | `0`, **8722 job** | `checks/lake-full-final.log` |
| `lake env lean Collatz/Level4_2AdicFinitaryBridge/checks/EdgeCases.lean` | `0` | `checks/edge-cases.log` |

La scansione del log finale completo non trova `warning:` o `error:`. Nel modulo non compaiono `sorry`, `admit`,
`native_decide`, `opaque` o dichiarazioni `axiom`.

## 2. Assiomi

Generazione ed esecuzione:

```bash
python3 Collatz/Level4_2AdicFinitaryBridge/work/generate_axioms.py
lake env lean Collatz/Level4_2AdicFinitaryBridge/checks/Axioms.lean
python3 Collatz/Level4_2AdicFinitaryBridge/work/check_axioms.py
```

Risultato:

```text
PASS: 386/386 named public declaration reports
PASS: only standard axioms: Classical.choice, Quot.sound, propext
PASS: no missing, duplicate, extra, or unexpected axiom report
```

Le 386 voci comprendono 243 `theorem`, 24 `lemma`, 103 `def`, 13 `abbrev` e 3 `structure`. I tre lemmi `private`
non sono indirizzabili con un nome pubblico dal file esterno di audit e sono verificati dal build del modulo.
Nessun report contiene `sorryAx` o assiomi custom.

Output reale: `checks/axioms.log`. Copertura: `checks/declarations.json` e `checks/axioms-summary.json`.
I 12 report dei test mirati in `checks/edge-cases.log` usano anch'essi soltanto gli assiomi standard.

## 3. Test indipendenti

Comando:

```bash
python3 Collatz/Level4_2AdicFinitaryBridge/work/finite_tests.py
```

Esito `0`, tutti `PASS`; log `checks/finite-tests.log`, riepilogo `checks/finite-tests-summary.json`.

| Copertura | Controlli |
|---|---:|
| Tutte le parole di lunghezza `≤ 6` | 127 |
| Candidati per unicità dei prefissi | 5.461 |
| Proiezioni di Eulero | 769 |
| Equazioni periodiche fino al livello `8` | 1.134 |
| Proiezioni periodiche | 5.670 |
| Identità di orbita naturale | 455 |
| Cifre binarie ordinarie | 845 |
| Casi `S = 0` fino a periodo `64` | 65 |
| Casi `S = 1` fino a periodo `64` | 2.080 |
| Casi degeneri `ZMod 1` | 127 |
| Periodo positivo di zero | 1 |

Nell'intervallo esaustivo `k ≤ 64`, i soli testimoni positivi per `S = 1` sono `(1,2,0)` e `(2,2,1)`; il solo
testimone dispari è `n = 1`. Per `k ≥ 3`, il test controlla che `Λ = 2^k-3` sia dispari e almeno `5`, quindi non
possa dividere `C = 2^i`. Il programma verifica prima anchor manuali, fra cui `-1`, i due cicli banali e `1/5`.

`checks/EdgeCases.lean` conferma nel kernel i dati e i cicli effettivi delle due parole, l'uguaglianza dei rispettivi
stati con `natTo2Adic 1` e `natTo2Adic 2`, il caso `S = 0`, `ZMod 1`, il punto fisso negativo e la differenza fra
parità accelerata e cifre binarie. Inoltre `all_finitary_cycle_exclusion_false` confuta la versione della forte
ostruzione su tutti i finitari, zero incluso.

## 4. Revisione Ultramath e controlli Siege

Lo swarm `smxxc14uh`, sei membri con modello `moonshotai/kimi-k3.1-pro`, è terminato **solved**. Tutti i report
`m1`–`m6` sono stati accettati dopo lettura e ricompilazione personale. Il dettaglio e i limiti di indipendenza
sono in `checks/23-model.md`.

Il primo controllo Lean `#11` è stato ritirato perché il parser ometteva 36 dichiarazioni con attributi; il
controllo completo ripetuto è `#14` per il claim poi ritirato. Successivamente il claim `#8` è stato ritirato per
il dominio non positivo; il claim `#17` è poi stato sostituito con il claim finale `#23` per non rivendicare l'abitabilità della forte ipotesi.

Sono registrati:

- lettura della copia pulita: `checks/23-read.md` (`self`, non indipendente);
- ricomputazione: `checks/23-compute.md` (`compute`);
- build e assiomi: `checks/23-lean.md` (`lean`);
- componenti e audit da altri modelli: `checks/23-model.md` (`model`).

Il comando

```bash
python3 .skill/siege-workflow/scripts/ledger.py gate Collatz/Level4_2AdicFinitaryBridge
```

restituisce:

```text
PROVED #23. The argument was checked by: lean, model.
  self: PASS: dominio positivo e scaricamento di hx.1 verificati; nessuna abitabilita' della forte ipotesi rivendicata
  compute: PASS: tutti i test, anchor sul periodo di zero e 12 test kernel inclusa la confutazione all-finitary
  lean: PASS: modulo corretto zero warning, Collatz 8710 job, completa 8722 job, 386/386 report con soli assiomi standard
  model: PASS: componenti e contromodelli da sei direzioni Ultramath, correzione positiva successiva verificata dal kernel
```

## 5. Limiti e controlli non rivendicati

- `LyapunovDescentHypothesis` non è dimostrata: la discesa puntuale resta un'ipotesi.
- `DiophantineFinitePrefixRigidity` e la forte `FinitaryCarryObstruction` sono argomenti espliciti della chiusura,
  non teoremi globali scaricati dal ponte. La forte ostruzione è ristretta ai finitari positivi:
  `nontrivialPeriodic_zero` dimostra che la versione su tutti i finitari sarebbe insoddisfabile.
- L'ostruzione supporto-finito/frequenza `1/2` è dimostrata, ma non implica la discesa. Il contromodello successore
  ha frequenza `1/2 < log 2 / log 3`, nessun ciclo positivo e nessuna discesa.
- Non esiste un'inversa universale `BoxAsDyadic → BoxPointwise`: `n ≠ 2` è il controesempio incluso.
- Le equivalenze periodiche positive richiedono `0 < Λ` e `0 < S`; `Λ > 0` da solo non dà integralità (`1/5`).
- Non viene identificato `parityState` di una parola arbitraria con `periodicState`.
- Le cifre `Nat.testBit` non sono la parità accelerata: il caso `n = 1`, tempo `2`, le distingue.
- La revisione da altri modelli copre i componenti; i wrapper finali del coordinatore sono coperti dal kernel e da
  una lettura dichiaratamente `self`, non da una seconda revisione indipendente completa.
- La fedeltà è riferita a `problem.md` e agli enunciati Lean. Nessuna nuova fonte arXiv o TauCeti è stata usata in
  questa integrazione; non si rivendica una verifica contro un nuovo articolo esterno.
