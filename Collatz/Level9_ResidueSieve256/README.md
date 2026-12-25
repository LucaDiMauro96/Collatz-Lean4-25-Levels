# Level 9 — Residue Sieve 256

Modulo autonomo Lean 4/Mathlib per il crivello affine modulo $2^8$, la classificazione completa delle classi di resto e l'accoppiamento LSB–MSB. **Non dimostra in modo incondizionato la congettura di Collatz.** I sorgenti dei Livelli 1–8 non sono stati modificati.

## File principali

- `CollatzResidueSieve256.lean`: modulo completo, con il solo `import Mathlib`.
- `proof.md`: stato Siege, enunciati, argomento e limiti.
- `VERIFICATION.md`: build, audit e tabella reale completa dei `#print axioms`.
- `checks/25-proof.md`: copia pulita dell'argomento verificato.
- `work/independent_checks.py`: audit aritmetico indipendente.
- `work/residue_table.csv`: tutti i 256 profili, non soltanto i sopravvissuti.
- `checks/SHA256SUMS`: manifest dei file verificati.

## Convenzioni di stato

- **[P]**: risultato dimostrato in ZFC, senza premesse aperte non scaricate.
- **[C]**: implicazione o equivalenza condizionata, con tutte le premesse visibili.
- **[H]**: proposizione residua aperta; nessun abitante viene costruito.
- **[X]**: controesempio che delimita un'inferenza non valida.

## Panoramica dei nove livelli

| Livello | Contenuto effettivo | Frontiera |
|---|---|---|
| **1 — Terras Density** | Dinamica accelerata, prefissi di parità modulo $2^k$, prodotto di Eulero e risultati di densità | [P]; nessuna convergenza puntuale globale |
| **2 — Sublinear Entropy** | Entropia binomiale, contrazione di Korec e decadimento sublineare | [P]; non implica verità puntuale |
| **3 — Diophantine Rigidity** | Formule di Böhm–Sontacchi, gap logaritmici e rigidità dei cicli | [P]/[C]/[H] distinti |
| **4 — 2-adic Finitary Bridge** | Torre 2-adica, stati coerenti, programmi finitari e cicli razionali | [P]/[C]; chiusure subordinate a ipotesi esplicite |
| **5 — Frontier Architecture** | Riduzioni costruttive, dinamica di `Nat.size`, contromodelli e pacchetti successivi | [P] per le riduzioni; [H] per la frontiera |
| **6 — Diophantine Continued Fractions** | Correzione affine, Legendre e ridotte, piccoli periodi e bilancio dei riporti | [P]/[C]; input aperti non abitati |
| **7 — Penultimate Bridge** | Bound sharp, certificati fino al periodo 19 e ponte condizionato al Livello 8 | [P]/[C]; Carry resta esplicito |
| **8 — Master Architecture e BitRunSieve** | Equivalenze canoniche, architettura maestra e certificati finiti di discesa/arrivo | [P]/[C]; nessuna prova globale incondizionata |
| **9 — Residue Sieve 256** | Crivello affine modulo 256, 37/219 classi, soglie 505/130/26, gabbia LSB–MSB e residui espliciti | Questo modulo; chiusura solo condizionata da [H] |

Questa catena è un'architettura di riduzioni e certificati: non trasforma le ipotesi [H] dei livelli precedenti in risultati dimostrati.

## Risultati principali del Livello 9

### Affine e invarianza

Per $T^k(n)$ e il numero $S$ di passi dispari, il modulo dimostra

$$2^kT^k(n)=3^Sn+C.$$

La parola di parità, $S$ e $C$ dipendono soltanto da $n\bmod 2^k$. Inoltre, per $j\le k$,

$$T^j(n)\equiv T^j(r)\pmod {2^{k-j}},$$

e vale il trasporto esatto

$$T^k(n)=T^k(n\bmod 2^k)+3^S\lfloor n/2^k\rfloor.$$

Il teorema `modular_descent_of_small_odd_count` deduce $T^k(n)<n$ da $3^S<2^k$ e $C<(2^k-3^S)n$. Il bound sharp è

$$C\le 2^{k-S}(3^S-2^S).$$

### Le tre soglie

| Bound | Significato |
|---|---|
| **505** | Sufficiente, come richiesto, dal bound grossolano $C<3^8$ e dal gap almeno 13; non è ottimale. |
| **130** | Bound uniforme sharp dal rapporto $C/(256-3^S)$; il massimo è $1688/13$ al residuo 248. |
| **26** | Minima soglia globale dopo il controllo finito fra 26 e 129; a 25 si ha $T^8(25)=26$. |

Per $n\ge26$, e quindi per $n\ge505$, la mancata discesa a otto passi implica `Survives8 (n % 256)`. La caratterizzazione completa delle non-discese usa i 37 residui oppure le otto eccezioni $\{0,1,2,7,9,18,19,25\}$.

### I 37 residui sopravvissuti

`Survives8 r` significa almeno sei passi dispari su otto. La tabella seguente riporta, per ogni residuo sopravvissuto, $S$, il correttore $C$ e $T^8(r)$. Tutti i 256 profili e le parole di parità sono in `work/residue_table.csv`.

| # | $r$ | $S$ | $C$ | $T^8(r)$ |
|---:|---:|---:|---:|---:|
| 1 | 27 | 7 | 2903 | 242 |
| 2 | 31 | 6 | 697 | 91 |
| 3 | 41 | 6 | 1087 | 121 |
| 4 | 47 | 6 | 809 | 137 |
| 5 | 54 | 6 | 1850 | 161 |
| 6 | 55 | 6 | 1121 | 161 |
| 7 | 62 | 6 | 1394 | 182 |
| 8 | 63 | 6 | 665 | 182 |
| 9 | 71 | 6 | 977 | 206 |
| 10 | 82 | 6 | 2174 | 242 |
| 11 | 83 | 6 | 1445 | 242 |
| 12 | 91 | 6 | 989 | 263 |
| 13 | 103 | 7 | 2579 | 890 |
| 14 | 111 | 6 | 745 | 319 |
| 15 | 121 | 6 | 1391 | 350 |
| 16 | 126 | 6 | 1330 | 364 |
| 17 | 127 | 7 | 2059 | 1093 |
| 18 | 137 | 6 | 1247 | 395 |
| 19 | 155 | 6 | 925 | 445 |
| 20 | 159 | 7 | 2219 | 1367 |
| 21 | 167 | 6 | 881 | 479 |
| 22 | 169 | 7 | 3389 | 1457 |
| 23 | 191 | 7 | 2123 | 1640 |
| 24 | 206 | 6 | 1634 | 593 |
| 25 | 207 | 6 | 905 | 593 |
| 26 | 222 | 6 | 1490 | 638 |
| 27 | 223 | 6 | 761 | 638 |
| 28 | 225 | 6 | 1607 | 647 |
| 29 | 231 | 6 | 817 | 661 |
| 30 | 233 | 6 | 1151 | 668 |
| 31 | 235 | 6 | 1229 | 674 |
| 32 | 239 | 7 | 2363 | 2051 |
| 33 | 251 | 6 | 1085 | 719 |
| 34 | 252 | 6 | 2660 | 728 |
| 35 | 253 | 6 | 1931 | 728 |
| 36 | 254 | 7 | 4118 | 2186 |
| 37 | 255 | 8 | 6305 | 6560 |

I conteggi sono certificati nel kernel sia sulle liste esplicite sia su `Finset.range 256`: **37 sopravvissuti e 219 classi buone**. L'istogramma per $S=0,\ldots,8$ è $1,8,28,56,70,56,28,8,1$.

## Gabbia LSB–MSB

Per $s\ge1$, $Nat.size\ x=s$ equivale a $2^{s-1}\le x<2^s$. Se $x'<x$ resta nella stessa fascia, la distanza dal bordo inferiore diminuisce strettamente. Il lemma generale richiede il certificato size-or-value a **ogni** valore della fascia: l'induzione forte riparte dal valore minore e produce un calo positivo di `Nat.size`, anche con passi intermedi che crescono di taglia.

`value_descent_chain_forces_size_drop` espone il caso di sola discesa numerica. La versione bounded-gap dà

$$k\le B\left(n-2^{s-1}+1\right);$$

nel caso di discesa a un passo, `oneStep_value_descent_chain_forces_size_drop` usa $n<2^s=2\cdot2^{s-1}$ e ottiene direttamente $k\le2^{s-1}$.

Il modello $4\leftrightarrow5$ mostra che eventi buoni e sola permanenza nella fascia non bastano: serve il controllo numerico cumulativo.

## Residui e chiusura condizionata

La forma minima [H] richiede discesa critica positiva da ogni input grande la cui classe sopravvive. Essa implica `CarryOverflowNonPersistence`; da Carry segue la convergenza accelerata per induzione ben fondata. La convergenza implica a sua volta la residua, che quindi è esattamente di forza Collatz.

La precedente forma rafforzata good-visit/non-growth è invece **confutata** e non è più esposta come ipotesi: a `n=505`, il primo passo dà `758`, con `Nat.size 505=9` e `Nat.size 758=10`, contro il vincolo di non-crescita al tempo `1`. Il teorema `highOddVisitNonGrowth_residue256_refuted` conserva soltanto questo risultato negativo, con la formula legacy espansa; i quattro bridge vacui sono stati eliminati. `HighOddDensityResidue256Conjecture` resta l'unica frontiera residua aperta del modulo.

## Verifica

- Build diretta e `lake build` completo: zero errori e zero warning.
- **338/338** rapporti pubblici `#print axioms`, più 15 dichiarazioni private coperte dalla build.
- Solo `propext`, `Classical.choice`, `Quot.sound`; 16 attributi `simp` e 3 apostrofi inclusi.
- Audit indipendente su tutti i 256 profili, i 502 casi piccoli e i controesempi.
- Gate Siege: **PROVED #25**, controllato da `lean`, `model` e `compute`.
