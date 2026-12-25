# Controllo Lean del claim #17

Tipo: `lean`, toolchain Lean `4.33.1`, Mathlib precompilata del progetto.

## Build del modulo esatto

```bash
lake env lean Collatz/Level4_2AdicFinitaryBridge/Collatz2AdicFinitaryBridge.lean
```

Esito `0`, `checks/build-final.log` vuoto: zero errori e zero warning. Il file ha il solo `import Mathlib` e
nessuna occorrenza di `sorry`, `admit`, `native_decide`, `opaque` o dichiarazione `axiom`.

```bash
lake build Collatz
```

Esito `0`: **Build completed successfully (8710 jobs)**, log `checks/lake-collatz-final.log`.

```bash
lake build
```

Esito `0`: **Build completed successfully (8722 jobs)**, log `checks/lake-full-final.log`; la scansione non trova
`warning:` o `error:`.

## Assiomi

```bash
python3 Collatz/Level4_2AdicFinitaryBridge/work/generate_axioms.py
lake env lean Collatz/Level4_2AdicFinitaryBridge/checks/Axioms.lean
python3 Collatz/Level4_2AdicFinitaryBridge/work/check_axioms.py
```

Esiti `0`: **386/386** report sulle dichiarazioni pubbliche nominate. Ogni report è un sottoinsieme di
`propext`, `Classical.choice`, `Quot.sound`; non compaiono assiomi custom o `sorryAx`. I tre lemmi `private`
non hanno un nome pubblico da stampare dal file di audit e sono controllati dal build del modulo. Log:
`checks/axioms.log`, `checks/axioms-check.log`, `checks/axioms-summary.json`.

`checks/EdgeCases.lean` compila con esito `0`, senza warning, e stampa 12 report con soli assiomi standard;
log `checks/edge-cases.log`.

## Fedeltà degli enunciati

Il controllo kernel non stabilisce da solo la fedeltà alla fonte. Per essa sono stati confrontati `problem.md`,
i tipi delle dichiarazioni pubbliche e i contromodelli incorporati, come documentato in `checks/8-read.md` e
`checks/8-model.md`.
