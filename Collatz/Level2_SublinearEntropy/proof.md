**Status: PROVED — il Livello 2 richiesto è formalizzato e verificato in ZFC/Lean.**

Il gate Siege riporta:

```text
PROVED #7. The argument was checked by: lean, model.
  model: PASS: lettura di fedelta' degli enunciati, soglie, bordi, denominatori e variante per famiglie P_k; nessun gap
  compute: PASS: ricomputazione finita di entropia, code, conteggi, Lyapunov e blocco cattivo con k0 effettivo, exit 0
  lean: PASS: Lean e Lake exit 0, zero warning, 156/156 report assiomatici standard
```

## Enunciato dimostrato

Per ogni `thetaKorec < θ < 1`, esistono `k₀ : ℕ` e `δ > 0`, con `δ` dato
esplicitamente da un gap entropico, tali che per ogni `k ≥ k₀` la frazione dei
valori in `[2^k,2^(k+1))` che non hanno alcun `m∈Icc 1 k` con
`T^m(n)<n^θ` è al più `(k+1)exp(-δk)`. In particolare la frazione tende a
zero e quella complementare tende a uno.

Il modulo dimostra inoltre:

- nonnegatività e massimo `log 2` dell'entropia binaria, con valore a `1/2`;
- bound `choose k j ≤ exp(k H(j/k))`, compresi tutti i bordi;
- code binomiali normalizzate con `γ(c)=log2-H(c)>0` per `c>1/2`;
- biiezione dei prefissi modulo `2^k` e conteggio `Nat.choose k j` sui blocchi;
- stima sub-lineare con il termine `S log(1+1/(3n^θ))`;
- `BoxQuantDyadic`, `BoxAsDyadic` e la variante per famiglie `P k`, necessaria
  perché l'intervallo `Icc 1 k` dipende da `k`;
- una seconda prova esponenziale indipendente tramite tilt di Chernoff.

## Scelta esplicita dei parametri

Con `β=θlog2/log3`, si prende `c=(1/2+β)/2`, così `1/2<c<β`. Il tasso è
`δ=γ(c)=log2-H(c)>0`. La scala è `k₀=ceil((β-c)⁻¹)`. Dalla non-discesa
segue `βk<S+1`; per `k≥k₀` si ottiene `ck<S`, quindi i cattivi appartengono
alla coda entropica superiore.

## Verifiche

- `lake env lean Collatz/Level2_SublinearEntropy/CollatzSublinearEntropy.lean`:
  exit 0, zero errori e zero warning.
- `lake build Collatz`: exit 0, 8708 job.
- `python3 Collatz/Level2_SublinearEntropy/verify.py`: 156/156 report reali di
  `#print axioms`, soltanto `propext`, `Classical.choice`, `Quot.sound` o
  sottoinsiemi; nessun `sorry`, `admit`, `native_decide`, `opaque` o assioma
  custom.
- `python3 Collatz/Level2_SublinearEntropy/checks/recompute.py`: tutti i test
  finiti superati, incluso il caso `θ=0.999`, `k=16,17` con il vero `k₀`.

La tabella completa è [`VERIFICATION.md`](VERIFICATION.md); i log sono in
[`checks/build.log`](checks/build.log),
[`checks/lake-build.log`](checks/lake-build.log) e
[`checks/recompute.log`](checks/recompute.log). L'audit degli enunciati è in
[`checks/7-read.md`](checks/7-read.md).

## Limite del risultato

Questo è un teorema di densità/contrazione sub-lineare, non una prova puntuale
di Collatz. La rigidità diofantea necessaria a trasferire il risultato agli
insiemi di misura zero resta [H] nel Livello 3 e non viene usata qui.
