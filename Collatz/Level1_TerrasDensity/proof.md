**Status: NOT YET — il brief completo non è acquisito come teorema puntuale; il risultato di densità e tutta l'infrastruttura sono invece dimostrati e verificati.**

Il gate Siege riporta: `NOT YET: the goal #1 is open`. Il goal comprende
infatti anche `lyapunov_descent_of_cesaro_lt_threshold` e la limitatezza dalla
sola rigidità diofantea. Non sono stati dichiarati come teoremi perché il
passaggio dal coefficiente alla discesa effettiva non è stato dimostrato.

## Risultato stabilito

Il modulo [`Standalone/CollatzDeltaErgodic.lean`](Standalone/CollatzDeltaErgodic.lean)
dimostra in ZFC/Lean, senza ipotesi nascoste:

1. la codifica di Gauss–Terras: i prefissi di parità di lunghezza `k` sono in
   biiezione con i residui modulo `2^k` e con le parole `(Fin k → Bool)`;
2. la commutazione shift/orbita e la distribuzione uniforme delle fibre;
3. l'identità esatta di Eulero e la disuguaglianza logaritmica in forma di
   Cesàro, con `correctionSum ≤ N/3` esplicito;
4. `0 < thetaCrit < 1`, `3^thetaCrit = 2` e `1/2 < thetaCrit`;
5. la frequenza `1/3` del ciclo classico e `1/2` del ciclo accelerato;
6. la misura di Bernoulli, i cilindri, lo shift measure-preserving e la
   frequenza `1/2` quasi ovunque tramite la legge forte;
7. **`terras_density`**: la proporzione dei valori in `[2,2^N)` senza discesa
   entro il tempo `N` tende a zero;
8. la limitatezza per induzione ben fondata sotto l'ipotesi esplicita di
   discesa per ogni `n>1`, e la versione con rigidità **più** l'ipotesi di
   discesa di Lyapunov.

## Dimostrazione della densità, in breve

Per `x ≥ 2` dispari vale `T(x) ≤ 7x/4`, mentre ai pari `T(x)=x/2`.
Un'orbita di `n ≥ 2` che non scende fino a `N` soddisfa quindi

```
log(T^N n) - log n ≤ S_N log(7/2) - N log 2.
```

Poiché `7^11 < 2^31`, il coefficiente `(11/20)log(7/2)-log2` è negativo.
Ne segue che ogni prefisso senza discesa ha `S_N/N > 11/20`. La legge forte
dà media `1/2` quasi ovunque; la convergenza in misura implica che gli eventi
sopra `11/20` hanno misura tendente a zero. La biiezione dei prefissi converte
questa misura nel numero dei residui eccezionali. Infine, per `N≥2`, la
normalizzazione su `[2,2^N)` differisce al più per un fattore due da quella su
tutti i residui modulo `2^N`.

## Gap esatti del brief

- La condizione `limsup S_N/N < log2/log3` fa scendere il coefficiente
  `3^S_N/2^N`, ma il termine additivo dell'iterata affine non viene controllato
  dalla stima `N/3`. L'uguaglianza generale fra *coefficient stopping time* e
  stopping time classico è una congettura di Terras, non un lemma utilizzabile.
- Una singola discesa implica un valore finito dell'orbita, ma non che ogni
  coda sia limitata né che si entri in un ciclo. Per questo la limitatezza usa
  una discesa disponibile per ogni valore maggiore di `1`.
- Gli interi formano un sottoinsieme numerabile, quindi nullo, dello spazio di
  Cantor. La frequenza quasi ovunque e la densità asintotica non escludono i
  singoli punti eccezionali. `DiophantineFinitePrefixRigidity` rimane quindi
  un'ipotesi [H].

## Verifiche effettuate

- `python3 Collatz/Level1_TerrasDensity/verify.py`: exit 0; **159/159** report di `#print axioms`,
  0 errori e 0 warning; solo `propext`, `Classical.choice`, `Quot.sound` o
  sottoinsiemi; nessun `sorry`, `admit`, `native_decide` o assioma custom.
- `lake build Collatz`: exit 0, 8707 job.
- `lake build`: exit 0, 8719 job; nessun warning, errore o `sorryAx` nel log.
- Lettura indipendente del coordinatore (`checks/6-read.md`): nessun gap nella
  formulazione della densità, nelle ipotesi dei teoremi di libreria o nei casi
  limite considerati.
- Ricomputazione (`checks/6-recompute.py`): biiezione dei prefissi e
  implicazione no-descenza/media alta verificate esaustivamente per `N=1..8`;
  `7^11 < 2^31` ricomputato.
- La tabella completa è [`VERIFICATION.md`](VERIFICATION.md), i log sono in
  [`checks/build.log`](checks/build.log),
  [`checks/lake-build.log`](checks/lake-build.log) e
  [`checks/lake-build-all.log`](checks/lake-build-all.log).

Non sono state saltate verifiche Lean. La revisione matematica esterna ha
usato Terras (1976), Kontorovich–Lagarias (Theorems 2.1–2.2 in
[arXiv:0910.1944](https://arxiv.org/abs/0910.1944)) e la distinzione esplicita
fra coefficiente e discesa in [arXiv:1709.03385](https://arxiv.org/abs/1709.03385).
Queste fonti motivano il risultato e il gap, ma la certificazione finale è il
codice Lean compilato, non una citazione.
