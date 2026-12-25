# Level 15 — Multi-Step Barrier Dynamics

## Stato: obiettivo letterale refutato, matematica corretta dimostrata

Il modulo `CollatzBarrierDynamics.lean` è autonomo con solo `import Mathlib`. L'obiettivo letterale congiunto è **REFUTED**: alcune identità richieste sono false. Le formule corrette, le refutazioni, le barriere `00`, la classificazione dei blocchi e il certificato finito sono invece dimostrati in ZFC con i soli assiomi standard `propext`, `Classical.choice`, `Quot.sound`.

Non viene abitato alcun drift globale e non viene affermata la convergenza incondizionata di Collatz. La convergenza compare soltanto come conclusione condizionale da ipotesi esplicite.

## 1. Passi pari: la correzione di parità

Le definizioni canoniche sono `Nat.popCount n := n.bits.count true`, `bitIslands n := Nat.popCount (n ^^^ (n >>> 1))` e `barrierPotential n := Nat.size n+Nat.popCount n+bitIslands n`.

Per `n=2m`, le leggi corrette sono

$$I(n/2)+(m\bmod2)=I(n),\qquad P(n/2)+1+(m\bmod2)=P(n),$$

dove la seconda richiede `m≠0`. Quindi:

- se `n%4=0`, `I(n/2)=I n` e `P(n/2)+1=P n` (per `n≠0`);
- se `n%4=2`, `I(n/2)+1=I n` e `P(n/2)+2=P n`.

L'invarianza universale e il calo universale di 1 sono falsi già a `n=2`: `I2=2`, `I1=1`, `P2=5`, `P1=3`.

Per `e≥1`, `2^e∣n` e quoziente non nullo, la telescopia corretta è

$$P(n/2^e)+e+(n/2^e\bmod2)=P n.$$

Omettere il termine di parità è equivalente a richiedere che il quoziente finale sia pari. Se è dispari, il calo è `e+1`. Il controesempio minimale è `n=2,e=1`.

## 2. Run dispari e blocchi

Per `r≥1` e `Odd m`, il primo bit uno aggiunto crea una transizione; i successivi estendono lo stesso run. Ne segue

$$I(2^rm-1)=I(m-1)+1,$$

non `+2`. Il modulo dimostra anche `popCount(2^rm-1)=popCount(m-1)+r`, `size(2^rm-1)=size(m-1)+r` e

$$P(2^rm-1)=P(m-1)+2r+1.$$

La legge richiesta `+2` è refutata per ogni coppia ammissibile; in particolare `I(2^r-1)=1`.

Per ogni `r,m`, anche senza `Odd m`, l'orbita soddisfa `acceleratedOrbit(2^r*m-1) r=3^r*m-1`. Se `2^e∣3^r*m-1`, il blocco successivo dà

$$acceleratedOrbit(2^rm-1,r+e)=(3^rm-1)/2^e.$$

Il potenziale del blocco usa ancora la parità del quoziente:

$$P(N/2^e)+e+(N/2^e\bmod2)=P(N),\qquad N=3^rm-1.$$

La differenza effettiva `blockPotentialChange` è in `Int`, senza sottrazione naturale troncata:

$$\Delta P=P(N)-P(m-1)-(2r+e+1+(N/2^e\bmod2)).$$

`blockPotentialChange_sign` fornisce il test esatto di crescita/zero/calo.

### I sedici blocchi `1≤r,e≤4`

| r | e=1 | e=2 | e=3 | e=4 |
|---|---:|---:|---:|---:|
| 1 | 1 | 3 | 3 | 11 |
| 2 | 1 | 1 | 1 | 9 |
| 3 | 1 | 3 | 3 | 3 |
| 4 | 1 | 1 | 1 | 1 |

Per `m>0`, questi sono i residui unici modulo `2^e` che danno la divisibilità necessaria. **Non determinano il segno di `ΔP`:** 48 testimoni kernel mostrano che ogni residuo ammette crescita, uguaglianza e calo. Il sostituto corretto è il test di soglia, non una partizione per residuo. Il caso `m=0` conserva esplicitamente l'anomalia da sottrazione troncata.

## 3. Barriere `00`

`hasDoubleZeroAt n p := (n/2^p)%4=0`. Per ogni `n`,

$$hasDoubleZeroAt(n/2,p)\iff hasDoubleZeroAt(n,p+1),$$

quindi il dimezzamento trasla la barriera e l'ipotesi `Even n` è ridondante. Inoltre `n%8=0` equivale ad avere barriere ai tagli 0 e 1.

Il modulo distingue gli zeri interni dagli zeri impliciti oltre il bit più significativo: divisibilità per `2^(p+2)` è sufficiente ma non necessaria. Persistenza alla stessa posizione e monotonia sono refutate a `n=4,p=0`; solo le leggi di shift esatte sono affermate.

## 4. Certificato finito: `c=12` è falso, `c=13` è ottimo sull'intervallo

A `n=31`, `size=5`, `P=11`: nessun `1≤k≤61` fa scendere `P`, mentre `acceleratedOrbit 31 62=10` e `P(10)=10`. Quindi `12*size 31=60` non basta.

Il main contiene direttamente:

- `finite_c13`: per ogni `3≤n<65536`, esiste `k∈[1,13*size n]` con `P(acceleratedOrbit n k)<P n`;
- `finite_c13_isLeast`: ogni costante naturale valida su tutto quell'intervallo è almeno 13.

La prova usa 256 chunk ordinari: il primo da 253 e gli altri da 256 testimoni, per 65.533 input. Ogni chunk controlla bound e calo con `decide`; il dispatch finale su `n/256` non è una valutazione monolitica globale e non usa `native_decide`.

Gli audit Python e C++ riproducono tutte le righe e stabiliscono esternamente la minimalità di ogni tempo fornito: `c=12` fallisce solo a 31, il massimo rapporto è `62/5`, il massimo primo tempo è 133 a 45127. Questi dati non implicano un bound globale `c=13` né Collatz.

## 5. Drift e chiusura condizionale

`BoundedBarrierPotentialDrop c` quantifica su **tutti** `n≥3`. Da tale ipotesi, induzione forte su `P` dimostra la convergenza accelerata; la simulazione di ogni passo accelerato con uno o due passi standard dà quella ordinaria.

Il predicato Level 12 è separato: `bitPotential α β n=α*size n+β*popCount n`, senza `bitIslands`. Anche da quel drift pesato si ottengono condizionalmente entrambe le congetture.

A `27→31` in tre passi, `P` scende 12→11, ma size resta 5 e popCount cresce 4→5: ogni potenziale Level 12 con `β>0` aumenta di `β`. Questo refuta il riuso diretto dello stesso testimone, non ogni possibile implicazione globale. Nessuna implicazione non dimostrata dal drift di `P` al predicato Level 12 viene asserita.

## Panoramica dei quindici livelli

| Livello | Contenuto effettivo | Frontiera |
|---|---|---|
| 1 — Terras Density | Prefissi diadici, prodotto di Eulero, densità | [P]; nessuna convergenza globale |
| 2 — Sublinear Entropy | Entropia binomiale e contrazione sublineare | [P]; non implica verità puntuale |
| 3 — Diophantine Rigidity | Equazioni dei cicli, gap logaritmici | [P]/[C]/[H] distinti |
| 4 — 2-adic Finitary Bridge | Stati 2-adici e programmi finitari | Ponti condizionati |
| 5 — Frontier Architecture | Riduzioni costruttive e `Nat.size` | Frontiera esplicita |
| 6 — Continued Fractions | Correzione, Legendre, piccoli periodi | Input aperti non abitati |
| 7 — Penultimate Bridge | Bound sharp e periodi fino a 19 | Carry condizionato |
| 8 — Master/Bit-Run Sieve | Equivalenze e certificati finiti | Nessuna prova globale |
| 9 — Residue Sieve 256 | 37 sopravvissuti su 256 | Chiusura solo da [H] |
| 10 — Survivor Tree 16 | 4127 genitori su 65536 | Chiusura condizionata |
| 11 — Adaptive Sieve | 559690 classi, run adattivi | Finestra lineare non abitata |
| 12 — Bit Entropy Potential | Hamming, run e potenziale | Finestra refutata; drift condizionato |
| 13 — Cycle Exclusion | Equazioni dei cicli, `K≤32`, discesa | `r≤64`; caso generale aperto |
| 14 — Carry Barrier Isolation | Barriera `00`, isole, `P` fino a 16383 | Drift globale non abitato |
| 15 — Multi-Step Dynamics | Leggi corrette, blocchi, barriere, `c=13` fino a 65535 | Obiettivo letterale `REFUTED`; drift globale aperto |

## Verifica

- Compilazione diretta: PASS in 1178.90 secondi; `lake build Collatz`: 8722 job; `lake build`: 8734 job; zero errori/warning.
- Audit installato: **418/418** rapporti `#print axioms` con soli assiomi standard; 15 dichiarazioni con attributi, zero apostrofi, 2 private coperte dalla build.
- `VERIFICATION.md`: 418 rapporti reali `#print axioms`, attributi e righe sorgente.
- `proof.md`: dimostrazioni, refutazioni e stato del gate.
- `checks/SHA256SUMS`: manifest deterministico degli artefatti.
- `work/integration/`: componenti congelati, assembler, dati e replay standalone.

La compilazione combinata è ad alto consumo: il replay standalone originale ha impiegato 1217.07 secondi e 14.72 GB di picco. Su questa VM da 15 GiB deve essere eseguita senza altre compilazioni concorrenti.
