# Level 16 — Island/Zero Compensation

## Stato: obiettivo letterale refutato, caso B certificato

Il modulo `CollatzIslandCompensation.lean` è autonomo con solo `import Mathlib`. L'obiettivo letterale congiunto è **REFUTED**: la compensazione universale fra aumento di isole e aumento di zeri e la disgiunzione discesa/accorciamento del prefisso sono false. Il kernel dimostra sia le refutazioni sia i sostituti matematici corretti, usando soltanto `propext`, `Classical.choice`, `Quot.sound`.

Il caso A — un invariante globale che chiuda il drift — **non è stato ottenuto**. Il caso B è invece certificato da controesempi finiti. Non viene abitato alcun drift globale e non viene affermata la convergenza incondizionata di Collatz: le implicazioni di convergenza conservano esplicitamente le loro premesse globali.

## 1. Bounds strutturali e doppi zeri interni

Le definizioni canoniche sono

$$zeroBits(n)=Nat.size(n)-Nat.popCount(n),\qquad
I(n)=Nat.popCount(n\mathbin{\mathtt{ XOR }}(n\gg1)).$$

Il modulo dimostra per ogni naturale le forme sharp

$$I(n)+n.bodd.toNat\le 2\,Nat.popCount(n),$$
$$I(n)\le 2\,zeroBits(n)+n.bodd.toNat.$$

Quindi $I(n)\le2\,zeroBits(n)+1$, più forte del bound richiesto con $+2$. Sono presenti anche la parità esatta `bitIslands_mod_two`, la semantica puntuale `testBit_transition` e gli esempi di sharpness 21 e 42.

Il pigeonhole dimostrato è più forte del richiesto:

$$n\ne0\land zeroBits(n)\ge I(n)\implies
\exists p<Nat.size(n),\ (n/2^p)\%4=0.$$

La versione con $zeroBits\ge I+1$ è il corollario `exists_internal_double_zero`. Il vincolo $p<Nat.size(n)$ esclude gli zeri impliciti oltre il MSB; `double_zero_at_size` mostra separatamente la posizione esterna vacua. Nonzeroness e forza dell'ipotesi sono verificate da controesempi espliciti.

## 2. Compensazione: identità esatta, non crescita garantita degli zeri

Tutte le differenze sono in `Int`. Per ogni coppia di naturali:

$$\Delta P=\Delta zeroBits+2\Delta popCount+\Delta I,$$
$$\Delta R_w=w\Delta zeroBits+(w+2)\Delta popCount+\Delta I.$$

Queste identità sono il sostituto valido della pretesa compensazione; non implicano che `zeroBits` aumenti. A $35\to53$ si ha $I:3\to5$, $Z:3\to2$, $P:12\to15$, $R_3:27\to31$. Altri cinque controesempi kernel sono 67, 71, 131, 135 e 143.

Nei 16 GrowthWitness del Level 15, i casi con $\Delta I=+2$ sono esattamente $(r,e)=(1,1),(2,3),(3,1)$, con $\Delta Z=0,-3,+1$. I primi due refutano anche la versione ristretta ai GrowthWitness.

### Correzione del caso $(r,e,m)=(1,4,116507)$

L'orbita corretta è

$$233013\to349520\to174760\to87380\to43690\to21845.$$

| Quantità | 233013 | 21845 |
|---|---:|---:|
| `Nat.size` | 18 | 15 |
| `Nat.popCount` | 10 | 8 |
| `bitIslands` | 9 | 15 |
| `zeroBits` | 8 | 7 |
| `barrierPotential` | 37 | 38 |
| `regPotential 3` | 83 | 76 |

Quindi $\Delta I=+6$, $\Delta Z=-1$, $\Delta P=+1$, $\Delta R_3=-7$. I valori precedentemente circolati $I:7\to17$, $Z:7\to9$, $P:34\to44$, $R_3:78\to89$ sono formalmente refutati.

## 3. Prefisso sopra il primo `00`: erosione del candidato invariante

`internalDoubleZeroPrefix` restituisce i bit strettamente sopra il primo `00` interno nella lettura MSB-first. Il tipo `Option` distingue assenza del doppio zero (`none`) da prefisso vuoto (`some []`). `prefixShortens` richiede che entrambi i prefissi esistano e che il secondo sia strettamente più corto.

La disgiunzione «discesa di $R_3$ oppure accorciamento del prefisso» fallisce esattamente nei cinque GrowthWitness

$$(2,1),\ (2,2),\ (3,1),\ (4,1),\ (4,2).$$

A $(2,2,33)$, $131\to74$, il potenziale resta $33\to33$ e il prefisso `[true]` resta invariato. Il controesempio più forte $79\to202$ dà $R_3:34\to38$, lunghezza del prefisso $1\to2$ e valore $1\to3$. Dunque l'erosione non dipende dalla convenzione `none`.

## 4. Passi pari e chiusura condizionale di Lyapunov

Per $n$ pari e $n/2\ne0$:

$$R_w(n/2)+w+(n/2)\%2=R_w(n).$$

Il calo è quindi $w$ oppure $w+1$. Per $w\ge3$ è dimostrata la conseguenza debole «almeno $w-1\ge2$»; l'uguaglianza esatta con $w-1$ è falsa, come mostra $n=4,w=3$.

`BoundedPotentialDrop` quantifica su ogni $n\ge3$ e richiede un calo positivo entro $c\,Nat.size(n)$. Da questa premessa esplicita, induzione forte sul potenziale dimostra la convergenza accelerata; la simulazione di ogni passo accelerato con uno o due passi standard dimostra quella ordinaria. Nessun abitante di `RegularizedPotentialDriftHypothesis` è costruito.

## 5. Certificato finito per `regPotential 3`

`RegWorks c` significa che ogni $3\le n<65536$ ammette un calo stretto di $R_3$ a un tempo positivo $k\le c\,Nat.size(n)$.

Il main contiene direttamente:

- `finite_reg_c13 : RegWorks 13`;
- `finite_reg_c12_refuted : ¬ RegWorks 12`;
- `finite_reg_c13_isLeast : IsLeast {c | RegWorks c} 13`;
- `reg_n27_first_drop` e `reg_n31_first_drop`.

Il certificato usa 256 chunk bilanciati: 253 testimoni nel primo e 256 negli altri 255, per 65.533 input. Ogni testimone usa `decide` ordinario; il dispatch finale ha 256 rami e non vi è enumerazione monolitica o `native_decide`.

L'audit Python indipendente stabilisce che $c=12$ fallisce esattamente a 27 e 31; i primi cali sono rispettivamente a $k=64$ e $k=61$, entrambi verso 20 con $R_3:26\to23$. Il massimo rapporto è $64/5=12{,}8$ a 27 e il massimo primo tempo è 132 a 45127. La minimalità di tutti i primi tempi nel CSV è evidenza esterna; Lean certifica l'intero bound finito e la minimalità della costante, oltre all'earliestness dedicata di 27 e 31. Nulla di ciò implica un bound globale o Collatz.

## Panoramica dei sedici livelli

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

## Verifica e riproduzione

- Sorgente SHA-256: `fb42f1eb177393325ef2a1396fb86f498005b385c05cdfd586b0f95b62a7ebef`.
- Build integrata dello swarm: PASS in 1463,63 secondi, zero errori/warning, 423/423 rapporti standard.
- Build diretta installata: `checks/module-direct.log` e `checks/module-direct.time`.
- Build Lake: `lake build Collatz` PASS con 8723 job; `lake build` PASS con 8735 job; zero errori/warning.
- Audit installato: `checks/release/Axioms.lean`, `checks/release/axioms.log` e la tabella completa in `VERIFICATION.md`.
- Certificato/dati: `work/integration/`, con assembler, componenti, CSV, audit e manifest originale.
- Manifest completo: `checks/SHA256SUMS`, generato due volte e verificato.
- Stato matematico e gate: `proof.md`, `checks/siege-gate.log`.

La compilazione combinata richiede circa 14,2 GB di picco: su questa VM va eseguita da sola, senza altre build Lean concorrenti.
