# Collatz — Livello 1 in ZFC, con i limiti espliciti

Il modulo [`Standalone/CollatzDeltaErgodic.lean`](Standalone/CollatzDeltaErgodic.lean)
è autonomo (`import Mathlib`) e usa il namespace `CollatzDeltaErgodic`.
Non dimostra né assume la congettura di Collatz.

## Risultati effettivamente dimostrati [P]

- dinamica classica `collatzStep` e accelerata `acceleratedStep`, orbite,
  parità e lemma `shift_parityVector`;
- biiezioni `parityPrefixFinEquiv` e `parityPrefixZModEquiv` fra residui
  modulo `2^k` e parole binarie di lunghezza `k`, con fibre di cardinalità 1;
- identità esatta `acceleratedOrbit_eq_eulerProduct` e stima logaritmica
  `log_acceleratedOrbit_sub_log_le_cesaro`;
- soglia `thetaCrit = log 2 / log 3`, con `thetaCrit_mem_Ioo`,
  `three_rpow_thetaCrit` e `half_lt_thetaCrit`;
- frequenza `1/3` del ciclo classico (`trivial_cycle_cesaro_frequency`) e
  frequenza `1/2` del ciclo accelerato;
- misura equa di Bernoulli, misura dei cilindri, shift measure-preserving e
  frequenza quasi ovunque `1/2` (`ae_tendsto_birkhoffAverage`), ottenuta
  tramite la legge forte dei grandi numeri di Mathlib;
- **`terras_density`**: la proporzione reale degli `n ∈ [2,2^N)` tali che
  `∀ k ≤ N, n ≤ acceleratedOrbit n k` tende a zero;
- limitatezza per induzione ben fondata sotto l'ipotesi esplicita che ogni
  `n>1` abbia un iterato strettamente minore (`collatz_bounded_of_descent`).

La densità è provata senza usare il teorema puntuale aperto: ai passi dispari
`x ≥ 2` si usa `T(x) ≤ 7x/4`. Un prefisso senza discesa ha dunque frequenza
dispari `> 11/20`; la legge forte, convertita in convergenza in misura, assegna
a questi eventi misura tendente a zero. La biiezione dei prefissi trasforma la
misura nella proporzione dei residui.

## Cosa resta aperto [H]

1. **`lyapunov_descent_of_cesaro_lt_threshold` non viene asserito.** La stima
   logaritmica con `correctionSum ≤ N/3` controlla il coefficiente `3^S/2^N`,
   non basta a dimostrare la discesa effettiva alla soglia `log 2/log 3`.
   Il *coefficient stopping time* e lo stopping time classico non vanno
   identificati: la loro uguaglianza generale è la congettura di Terras.
2. Una sola discesa non implica che l'orbita entri in un ciclo: servono discese
   iterate su tutte le code oppure limitatezza dell'intera orbita.
3. `DiophantineFinitePrefixRigidity` è una struttura-ipotesi del Livello 4.
   I teoremi `collatz_bounded_of_diophantine_rigidity_and_descent` e
   `collatz_reachesOne_of_diophantine_rigidity_and_descent` richiedono
   **anche** `LyapunovDescentHypothesis`; la versione dalla sola rigidità non
   è presentata come dimostrata.
4. L'immagine degli interi nello spazio simbolico è numerabile, quindi ha
   misura zero: il risultato quasi ovunque non si trasferisce a ogni intero.

Correzione: `1/2 < log 2/log 3` è **vera** (vale `log 3 < log 4 = 2 log 2`).
Il valore `1/3` riguarda il ciclo classico, non quello accelerato.

## Verifica riproducibile

Dalla radice del progetto:

```bash
lake build Collatz
python3 Collatz/Level1_TerrasDensity/verify.py
```

Esito misurato: **0 errori, 0 warning, 159/159 report `#print axioms`**.
Ogni dichiarazione verificata dipende soltanto da `propext`,
`Classical.choice`, `Quot.sound`, o da un loro sottoinsieme. Non compaiono
`sorry`, `admit`, `native_decide` o assiomi custom.

- [Tabella integrale delle 159 dichiarazioni](VERIFICATION.md)
- [Log Lean](checks/build.log)
- [Log Lake](checks/lake-build.log)
- [Nota metodologica Gauss–Eulero](METODO_GAUSS_EULERO.md)
- [Resoconto matematico e gap](proof.md)

Per rigenerare il modulo dai componenti verificati e ripetere il controllo:

```bash
python3 Collatz/Level1_TerrasDensity/work/assemble.py
python3 Collatz/Level1_TerrasDensity/verify.py
```

## Riferimenti

- R. Terras, *A stopping time problem on the positive integers*, Acta
  Arithmetica 30 (1976), 241–252, [DOI](https://doi.org/10.4064/aa-30-3-241-252).
- A. V. Kontorovich e J. C. Lagarias, *Stochastic Models for the 3x+1 and
  5x+1 Problems*, [arXiv:0910.1944](https://arxiv.org/abs/0910.1944),
  Theorems 2.1 e 2.2 (codifica dei prefissi e densità degli stopping time).
- M. Winkler, *Deterministic Structures in the Stopping Time Dynamics of the
  3x+1 Problem*, [arXiv:1709.03385](https://arxiv.org/abs/1709.03385), §2:
  la condizione sul coefficiente non implica da sola la discesa effettiva.
