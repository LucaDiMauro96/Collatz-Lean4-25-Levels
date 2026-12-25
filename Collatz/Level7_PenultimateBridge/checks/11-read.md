# Lettura `self` della copia pulita — Livello 7

## Esito

**PASS: nessun gap trovato in `checks/11-proof.md`.** Lettura dell'autore/integratore, non indipendente.

## Controlli effettuati

- Il bound sharp usa `(n+1)(A-B)=C+(A-B)≤B(Q-1)`, esattamente `scaled_gap_bound`. Il cast della sottrazione Nat
  avviene solo dopo `3^S<2^k`; `S≤k` è disponibile per la fattorizzazione delle potenze.
- La forma logaritmica usa `log(1+x)<x` solo con `x>0`. Il caso degenere non viene promosso a disuguaglianza stretta.
- La famiglia `(3,2t,t)` è distinta dai cicli effettivi. La scelta della coda richiede `2t>K0` e `t>5c`; non si
  confonde un controesempio affine con un controesempio a Collatz.
- La stessa `Admissible` è condivisa da lower, upper e confronto. `EffectiveBakerLogLinearBound` non contiene
  `OnlyTrivialPositiveCycles`; `SharpCorrectionComparison` non è abitata.
- Il cutoff affine include `S=0` e conta 129 coppie; l'orbita certificata copre `3≤n≤572`, `1≤k≤19`, senza estendersi
  a `k≥20` o a grandi periodi con denominatore ridotto piccolo.
- La cancellazione distinta `S` (tutti i dispari), `N` (nonoverflow), `O` (overflow), `E` (pari). `E≤O` è una
  compensazione di prefisso, non una densità asintotica o una prova di discesa.
- Carry usa `1≤k`, con `n=2` calcolato, `n=1` alla base e zero escluso. L'equivalenza Carry↔Level8 non viene
  nascosta; il pacchetto non è chiamato indipendente.
- Level 8 implica cicli banali riducendo il tempo modulo un periodo positivo qualsiasi; non si richiede minimalità.
- I cinque obblighi sono del vecchio Level 7/Lyapunov, non del campo unico Level 6. I tre cicli seguono da
  Carry→Level8, le due discese da Carry; la rigidità non è derivata né usata.
- Gli adapter `carry_*` e `finite_*` sono prove di uguaglianza tra implementazioni, non nuove ipotesi. `simp` sul passo
  è seguito da induzione sul conteggio dispari.

La corrispondenza è rispetto a `problem.md` e agli enunciati compilati. Le fonti esterne restano ausiliare [L] e non
costituiscono una riproduzione formale dei teoremi di Matveev, Baker o Rhin.
