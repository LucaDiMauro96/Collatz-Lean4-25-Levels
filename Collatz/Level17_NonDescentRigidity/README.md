# Level 17 — Non-Descent Rigidity

## Stato: parti principali dimostrate, obiettivo letterale refutato

Il modulo `CollatzNonDescentRigidity.lean` è autonomo con solo `import Mathlib`. L'identità affine, il bound della correzione, la rigidità delle parole di parità e lo scontro archimedeo–2-adico sono dimostrati incondizionatamente `[P]`, con i soli assiomi standard `propext`, `Classical.choice`, `Quot.sound`.

L'obiettivo letterale congiunto è invece **`REFUTED #3`**: $n=27$ non massimizza il primo tempo di discesa su $3\le n<4096$. Il massimo certificato dal kernel è 81, raggiunto da 703 e 1407; 27 ha primo calo a 59. Inoltre la forma stretta universale per $n\ge3,k\ge1$ resta **OPEN**, perché equivale a escludere ritorni in cicli non banali e non segue dall'argomento archimedeo.

Il vincolo RSS $<5$ GB **non è raggiunto**: il solo `import Mathlib` misura già circa 6,75 GB. Il modulo completo resta tuttavia intorno a 7,15 GB, compilato in pochi secondi e senza altre build concorrenti.

## 1. Identità affine e correzione esatta

Con $T(n)=n/2$ per $n$ pari e $T(n)=(3n+1)/2$ per $n$ dispari, `cycleOdds n k` conta gli input dispari nei primi $k$ passi. La correzione naturale soddisfa

$$C(n,0)=0,\qquad C(n,k+1)=\begin{cases}
C(n,k), & \text{passo pari},\\
3C(n,k)+2^k, & \text{passo dispari}.
\end{cases}$$

Il teorema `two_pow_mul_orbit_eq_three_pow_mul_add_correction` dimostra, per ogni $n,k$:

$$2^k\,acceleratedOrbit(n,k)=3^{cycleOdds(n,k)}n+C(n,k).$$

In forma di somma, se il passo $i$ è dispari, il suo contributo è $3^{S-S_i}2^{i-1}$ con $S_i$ numero di passi dispari fino a $i$. Quindi $C>0\iff S>0$ e $S\le k$.

Il bound viene dimostrato prima senza sottrazione:

$$2^S(C+2^k)\le3^S2^k.$$

Cancellando $2^S$ e usando $S\le k$ si ottiene

$$C\le(3^S-2^S)2^{k-S},$$

valido anche a $k=0$. L'uguaglianza è dimostrata sotto `OddSuffix`, cioè quando tutti i passi dispari sono gli ultimi; non basta il solo valore di $S$.

## 2. Euler–Gauss: la parola di parità è una classe modulo $2^k$

`parityWord n k` è la lista cronologica delle parità degli input ai tempi $0,\ldots,k-1$. Il teorema `parity_word_fixes_residue_mod_pow2` dimostra

$$parityWord(n_1,k)=parityWord(n_2,k)\iff n_1\equiv n_2\pmod{2^k}.$$

La direzione da congruenza a parola abbassa ogni congruenza attraverso un passo accelerato: da $2M$ a $M$. La direzione inversa usa la parità comune degli input e risale da $2^k$ a $2^{k+1}$; per un passo dispari si cancella 3, coprimo con il modulo. Il caso $k=0$ è incluso: parola vuota e modulo 1.

Di conseguenza, una parola prescritta ha al più una classe di resto che la realizza (`non_descent_class_uniqueness`). Su una parola condivisa anche $S$ e $C$ coincidono, perché dipendono solo dai bit. Infine l'identità affine dà immediatamente

$$2^k\mid3^S n+C(n,k),$$

senza alcuna ipotesi di non-discesa.

## 3. Scontro archimedeo–2-adico

Sia `NonDescentPrefix n k` la condizione $n\le acceleratedOrbit(n,j)$ per ogni $1\le j\le k$. Allora:

$$2^k n\le3^S n+C(n,k),$$

e quindi, quando $3^S<2^k$,

$$(2^k-3^S)n\le C(n,k).$$

La forma in `Int` evita ogni sottrazione naturale troncata; quella in `Nat` resta valida anche senza l'ipotesi di segno.

Il criterio sufficiente è incondizionato:

$$2^k\ge2\,3^S\ \land\ C<3^S n\implies
\exists j,\ 1\le j\le k\ \land\ acceleratedOrbit(n,j)<n.$$

La dimostrazione dà più precisamente il calo all'endpoint $j=k$: la non-discesa produrrebbe

$$2^k n\le3^S n+C<2\,3^S n\le2^k n,$$

una contraddizione.

### Perché la strict universale non viene affermata

Per $n>0$, l'espressione razionale richiesta equivale a $3^S+C/n$. Sotto l'identità affine, la forma non stretta equivale a $n\le acceleratedOrbit(n,k)$, quella stretta a $n<acceleratedOrbit(n,k)$ e l'uguaglianza a un ritorno $acceleratedOrbit(n,k)=n$.

Il risultato incondizionato è quindi **non stretto**. La strict segue solo con crescita esplicita oppure con non-discesa più non-ritorno. Per $k\ge1$, affermarla universalmente per ogni $n\ge3$ escluderebbe ogni ciclo positivo non banale: scegliendo il minimo del ciclo, tutto il prefisso sarebbe non-decrescente e l'ultimo punto sarebbe uguale al primo. Questo è un problema di esclusione dei cicli, non una conseguenza archimedea. Se $k=0$, la strict è persino falsa: entrambi i lati valgono 1.

## 4. Certificato finito leggero

Il namespace `Finite` contiene una ricerca fusa che conserva il valore corrente dell'orbita e la sua prova di soundness/firstness. Sedici chunk `by decide` ordinari coprono tutti i 4093 input: 15 da 256 e uno da 253. Non vi è enumerazione monolitica né `native_decide`.

I teoremi certificano:

- per ogni $3\le n<4096$, una prima discesa entro $12\,Nat.size(n)$;
- `IsFirstDescent 27 59` e valore 23;
- massimo 81, con `IsFirstDescent 703 81` e `IsFirstDescent 1407 81`;
- ogni prima discesa a 81 nel range implica $n=703\lor n=1407$;
- identità affine e bound della correzione su 27, 703 e 1407, inclusi $S$, $C$ e i valori numerici dei due lati.

Il primo tempo di 27 è dunque 59, ma il massimo è 81. Due implementazioni Python indipendenti confermano anche che 27 massimizza il rapporto $k/Nat.size(n)$ con $59/5$: questo ultimo è un audit esterno, non un teorema Lean aggiunto senza certificato.

## Panoramica dei diciassette livelli

| Livello | Contenuto effettivo | Frontiera |
|---|---|---|
| 1 — Terras Density | Prefissi diadici, prodotto di Eulero, densità | Nessuna convergenza globale |
| 2 — Sublinear Entropy | Entropia binomiale e contrazione sublineare | Non implica verità puntuale |
| 3 — Diophantine Rigidity | Equazioni dei cicli e gap logaritmici | Ipotesi aperte distinte |
| 4 — 2-adic Finitary Bridge | Stati 2-adici e programmi finitari | Ponti condizionati |
| 5 — Frontier Architecture | Riduzioni costruttive e `Nat.size` | Frontiera esplicita |
| 6 — Continued Fractions | Correzione, Legendre, piccoli periodi | Input aperti non abitati |
| 7 — Penultimate Bridge | Bound sharp e periodi fino a 19 | Carry condizionato |
| 8 — Master/Bit-Run Sieve | Equivalenze e certificati finiti | Nessuna prova globale |
| 9 — Residue Sieve 256 | 37 sopravvissuti su 256 | Chiusura solo da ipotesi esplicite |
| 10 — Survivor Tree 16 | 4127 genitori su 65536 | Chiusura condizionata |
| 11 — Adaptive Sieve | 559690 classi e run adattivi | Finestra lineare non abitata |
| 12 — Bit Entropy Potential | Hamming, run e potenziale | Finestra refutata; drift condizionato |
| 13 — Cycle Exclusion | Equazioni dei cicli, $K\le32$, discesa | Caso generale aperto |
| 14 — Carry Barrier Isolation | Barriera `00`, isole e potenziale finito | Drift globale non abitato |
| 15 — Multi-Step Dynamics | Leggi corrette, blocchi, barriere, $c=13$ finito | Obiettivo letterale refutato |
| 16 — Island/Zero Compensation | Bounds sharp, prefissi, $R_3$ finito | Caso B; nessun invariante globale |
| 17 — Non-Descent Rigidity | Affine, parole modulo $2^k$, discesa fino a 4095 | Massimo a 27 refutato; strict aperta |

## Verifica

- Candidato integrato: 234/234 rapporti `#print axioms` con soli assiomi standard e zero errori/warning.
- Build diretta installata: `checks/module-direct.log` e `checks/module-direct.time`.
- Build Lake: `checks/lake-collatz.log` e `checks/lake-all.log`.
- Tabella completa: `VERIFICATION.md`.
- Stato matematico e gate: `proof.md` e `checks/siege-gate.log`.
- Dati e componenti: `work/integration/`; manifest: `checks/SHA256SUMS`.
- Baseline RSS e modulo completo: `checks/release/resources.json`.

Non viene affermato alcun drift globale, nessuna esclusione generale dei cicli e nessuna dimostrazione di Collatz.
