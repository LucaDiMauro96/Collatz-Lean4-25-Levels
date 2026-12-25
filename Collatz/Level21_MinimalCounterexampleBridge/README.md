# Level 21 — Minimal Counterexample Bridge

## Stato: `PROVED #8`; `FiniteSupportNonTrapping` OPEN

`CollatzMinimalBridge.lean` è installato nella libreria `Collatz` e verificato con solo `import Mathlib`, zero errori/warning e i soli assiomi standard su **298/298 dichiarazioni**. Non contiene una dimostrazione globale di Collatz e non abita il predicato `FiniteSupportNonTrapping`: sono dimostrate soltanto le sue conseguenze logiche condizionate.

## Risultati dimostrati

### Discesa affine e divergenza degli odd count

Con $S_k=cycleOdds(n,k)$ e $C_k=cycleCorrection(n,k)$, il modulo dimostra

$$2^kT^k(n)=3^{S_k}n+C_k,$$

l'equivalenza additiva esatta di discesa e, quando $3^{S_k}\le2^k$, quella sottrattiva. Per un controesempio minimale ottiene

$$(2^k-3^{S_k})n\le C_k\le(3^{S_k}-2^{S_k})2^{k-S_k},$$

insieme all'esclusione cap/shell derivata da $2^{L-1}\le n$.

Se gli odd count sono limitati, monotonia li rende eventualmente costanti; anche la correzione e il numeratore affine stabilizzano. Per $n\ge1$, un tempo sufficientemente grande forza allora una discesa. Di conseguenza, su ogni orbita positiva senza discesa, `cycleOdds` tende a infinito. Non si usa la falsa affermazione che $C_k/2^k$ decresca con $S_k$.

### Residuo di Gauss e parole di parità

Per una parola $w$, con $a=3^{\#true(w)}$ e $m=2^{|w|}$, il residuo è il rappresentante canonico di

$$R(w)=-\operatorname{gcdA}(a,m)C(w)\pmod m.$$

Sono dimostrati $aR(w)+C(w)\equiv0\pmod m$, $0\le R(w)<m$ e l'unicità del rappresentante canonico. L'identità affine dà

$$R(\operatorname{parityWord}(n,k))=n\qquad(\operatorname{Nat.size}(n)\le k),$$

con shell e bit alti nulli per il controesempio minimale.

### Tutte le parole e i certificati finiti

La mappa dei vettori di parità è iniettiva fra tipi finiti della stessa cardinalità, quindi suriettiva. Ne segue che **ogni** lista Booleana di lunghezza $k$ è una parity word e che

$$\operatorname{parityWord}(R(w),|w|)=w.$$

I conteggi non sono quindi limitati a un sottoinsieme non caratterizzato di parole realizzate.

Per ogni $1\le L\le k\le12$, il modulo certifica le 78 cardinalità delle parole ribelli con residuo in shell $L$, trasferite da conteggi naturali a Finset. Trenta coppie hanno anche un teorema esplicito di uguaglianza con `∅`. I valori per riga, con $L=1,\dots,k$, sono:

| $k$ | Conteggi |
|---:|---|
| 1 | 1 |
| 2 | 0, 1 |
| 3 | 1, 1, 2 |
| 4 | 0, 0, 1, 4 |
| 5 | 0, 0, 1, 2, 3 |
| 6 | 0, 0, 1, 3, 5, 13 |
| 7 | 0, 0, 0, 1, 2, 7, 19 |
| 8 | 0, 0, 0, 0, 2, 6, 9, 20 |
| 9 | 0, 0, 0, 0, 2, 6, 19, 34, 69 |
| 10 | 0, 0, 0, 0, 2, 6, 15, 22, 45, 86 |
| 11 | 0, 0, 0, 0, 2, 7, 20, 46, 71, 139, 277 |
| 12 | 0, 0, 0, 0, 2, 6, 19, 32, 51, 98, 199, 387 |

Le coppie vuote sono `(1,2)`; `(1,4),(2,4)`; `(1,5),(2,5)`; `(1,6),(2,6)`; `(1,7),(2,7),(3,7)`; e `(1,k),(2,k),(3,k),(4,k)` per $8\le k\le12$.

Il calcolo usa `List.range'`, `List.countP`, `List.Nodup.card_eq_countP` e `Finset.card_bij`. Non usa `Fin.univ`, `native_decide` o filtraggi monolitici su `Fin 4096`.

## Frontiera NonTrapping

Sotto l'ipotesi esplicita `FiniteSupportNonTrapping`, ogni parity word sufficientemente lunga di un controesempio minimale è non ribelle. Quindi i tempi ribelli sono finiti e i tempi positivi non ribelli che soddisfano anche il lower bound sono infiniti.

**La verità del predicato resta OPEN.** I certificati arrivano soltanto a $k=12$ e gli audit numerici non vengono estrapolati. Nessuna stima di densità o mixing viene presentata come prova di questa frontiera.

## Verifica

- Build diretta: PASS, 21,83 s, picco **8.832.933.888 byte**.
- `lake build Collatz`: PASS, **8728 job**, 24,17 s, zero errori/warning.
- Assiomi: **298/298** rapporti reali, soltanto `propext`, `Classical.choice`, `Quot.sound`.
- Controlli pubblici: **36/36** in `checks/KeyStatements.lean`.
- Certificati: **78/78** conteggi naturali, **78/78** conteggi di parole e **30/30** Finset vuoti.
- Audit indipendente: 8191 parole e liste complete dei residui, NonTrapping ancora OPEN.
- Sigillo precedente: **94/94** voci del manifest di Level 20 verificate.
- Audit indipendente del modello m8: nessun gap sul sorgente installato e sulla clean proof; swarm **8/8** accettato.
- Gate: `proof.md` e `checks/siege-gate.log`.
- Tabella completa e comandi: `VERIFICATION.md`.
- Manifest deterministico: `checks/SHA256SUMS`.
