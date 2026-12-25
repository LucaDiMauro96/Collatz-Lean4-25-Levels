#!/usr/bin/env python3
"""Generate README.md with the exact 37-parent table and corrected densities."""
from pathlib import Path
import csv

level = Path(__file__).resolve().parents[1]
with (level / "work" / "parent_fiber_counts.csv").open() as handle:
    parents = list(csv.DictReader(handle))
assert len(parents) == 37
assert sum(int(row["children"]) for row in parents) == 4127

template = r'''# Level 10 — Survivor Tree 16

Modulo autonomo Lean 4/Mathlib per l'algebra a due blocchi, il sollevamento delle fibre e il crivello gerarchico a 16 passi. **Non dimostra in modo incondizionato la congettura di Collatz.** I sorgenti dei Livelli 1–9 non sono stati modificati.

## File principali

- `CollatzSurvivorTree16.lean`: modulo completo, con il solo `import Mathlib`.
- `proof.md`: stato Siege, enunciati, argomento e correzioni.
- `VERIFICATION.md`: build, audit e tabella reale dei `#print axioms`.
- `checks/26-proof.md`: copia pulita dell'argomento verificato.
- `work/independent_checks.py`: audit aritmetico indipendente.
- `work/full_survivor16_table.csv`: tutte le 6885 classi letterali, con i due conteggi di blocco, correttore, terminale e parola di parità.
- `work/survivor_tree16_table.csv`: le 4127 classi del sottoalbero corretto.
- `work/parent_fiber_counts.csv`: i 37 genitori e il numero esatto di figli per fibra.
- `checks/SHA256SUMS`: manifest dei file verificati.

## Convenzioni di stato

- **[P]**: risultato dimostrato in ZFC, senza premesse aperte non scaricate.
- **[C]**: implicazione o equivalenza condizionata, con premesse esplicite.
- **[H]**: proposizione residua aperta, non abitata.
- **[X]**: controesempio che delimita un'inferenza non valida.

## Panoramica dei dieci livelli

| Livello | Contenuto effettivo | Frontiera |
|---|---|---|
| **1 — Terras Density** | Prefissi di parità modulo $2^k$, prodotto di Eulero e densità | [P]; nessuna convergenza puntuale globale |
| **2 — Sublinear Entropy** | Entropia binomiale e contrazione sublineare di Korec | [P]; non implica verità puntuale |
| **3 — Diophantine Rigidity** | Formule di Böhm–Sontacchi, gap logaritmici e rigidità dei cicli | [P]/[C]/[H] distinti |
| **4 — 2-adic Finitary Bridge** | Torre 2-adica, stati coerenti, programmi finitari e cicli razionali | [P]/[C]; chiusure con ipotesi esplicite |
| **5 — Frontier Architecture** | Riduzioni costruttive, dinamica di `Nat.size` e contromodelli | [P] per le riduzioni; [H] per la frontiera |
| **6 — Diophantine Continued Fractions** | Correzione affine, Legendre e ridotte, piccoli periodi e riporti | [P]/[C]; input aperti non abitati |
| **7 — Penultimate Bridge** | Bound sharp, certificati fino al periodo 19 e ponte condizionato | [P]/[C]; Carry resta esplicito |
| **8 — Master Architecture e BitRunSieve** | Equivalenze canoniche e certificati finiti di discesa/arrivo | [P]/[C]; nessuna prova globale |
| **9 — Residue Sieve 256** | 37/219 classi, soglie 505/130/26, gabbia LSB–MSB e residui espliciti | [P]/[C]; chiusura solo da [H] |
| **10 — Survivor Tree 16** | Algebra a due blocchi, 6885 classi letterali, albero corretto 4127, soglie 573/3 | Questo modulo; chiusura solo da [H] |

La catena è un'architettura di riduzioni e certificati, non una dimostrazione cumulativa delle ipotesi [H].

## Due correzioni obbligatorie

### La gerarchia letterale è falsa

`Survives16 x := 11 ≤ cycleOdds x 16` non implica `Survives8 (x % 256)`. Il controesempio kernel è

$$x=73,\qquad S_8=5,\quad S_{16}=11,\quad T^8(73)=71,\quad T^{16}(73)=206.$$

Vi sono **2758** classi di questo tipo. Quindi la riduzione sulle sole $37\times256$ fibre non può descrivere tutte le 6885 classi letterali.

### Il conteggio grezzo supera il 9%

$$N_{16}=6885,\qquad \frac{6885}{65536}=10.50567626953125\%.$$

L'istogramma per $S=0,\ldots,16$ è la sequenza binomiale

$$1,16,120,560,1820,4368,8008,11440,12870,11440,8008,4368,1820,560,120,16,1.$$

Il predicato corretto è

$$\mathrm{TreeSurvives16}(x):=\mathrm{Survives8}(x\bmod256)\wedge\mathrm{Survives16}(x),$$

con **4127** classi, pari al **6.29730224609375%**. Le 2758 differenze sono esattamente i controesempi alla gerarchia.

## Confronto quantitativo del crivello

| Stadio | Numeratore/denominatore | Percentuale esatta |
|---|---:|---:|
| Mod 4 | $1/4$ | $25\%$ |
| Mod $2^8$, genitori del Livello 9 | $37/256$ | $14.453125\%$ |
| Mod $2^{16}$, `Survives16` letterale | $6885/65536$ | $10.50567626953125\%$ |
| Mod $2^{16}$, `TreeSurvives16` corretto | $4127/65536$ | $6.29730224609375\%$ |

La riduzione del sottoalbero è certificata sulle sole $37\times256=9472$ fibre. Il conteggio grezzo usa invece 256 chunk da 256 residui: nessuna confusione fra i due insiemi è consentita.

## Algebra a due blocchi e fibre

Per $T^k(n)$, il modulo dimostra

$$\operatorname{cycleOdds}(n,j+k)=\operatorname{cycleOdds}(n,j)+\operatorname{cycleOdds}(T^j n,k),$$

e la correzione composta

$$C_{j+k}=3^{S_2}C_j+2^jC_2.$$

Su ogni fibra $n=256q+r$ vale

$$T^8(256q+r)=3^{S_r}q+T^8(r).$$

Il residuo successivo dipende quindi da $r$ e da $q\bmod256$, cioè da $n\bmod65536$. In `ZMod 256`, $3^{64}=1$ e $3^{64-S}$ fornisce l'inversa esatta.

## Soglie e base finita

- **573**: minima soglia uniforme per il certificato del rapporto $C/(65536-3^S)$, con massimo $3713600/6487$ al residuo 65472; 572 è esplicitamente insufficiente.
- **6636**: bound grossolano da $C<3^{16}$ e gap 6487.
- **3**: minima soglia per la non-discesa congiunta ai tempi fissi `8` e `16`. Le uniche non-discese buone a 16 passi sono $0,1,2$.
- **2**: minima soglia per il diverso `SixteenStepDescentCertificate` esistenziale. A `n=2` basta `k=1`; i certificati a `0` e `1` sono confutati.

Per $n\ge3$, se né $T^8(n)<n$ né $T^{16}(n)<n$, allora valgono sia `Survives8 (n % 256)` sia `Survives16 (n % 65536)`. Questo è il sottoalbero, non un'implicazione dalla sola `Survives16`.

Otto chunk kernel certificano ogni $3\le n<573$ con discesa entro 64 passi; il massimo primo tempo è 59, a $n=27$.

## I 37 genitori e i loro figli

`children` indica $\#\{q<256\mid \mathrm{Survives16}(256q+r)\}$.

| # | genitore $r$ | $S_8$ | children |
|---:|---:|---:|---:|
__PARENT_ROWS__

Il totale è $28\cdot93+8\cdot163+219=4127$. La prova transposed-grid identifica questa somma con `Nat.count TreeSurvives16 65536`, quindi con la cardinalità effettiva del sottoalbero.

## Residui e chiusura condizionata

`HighOddDensityResidue16Conjecture N₀` richiede discesa critica positiva dal valore corrente sul sottoalbero. La variante letterale su `Survives16` è esposta separatamente e si restringe al sottoalbero per proiezione.

Fuori dal sottoalbero, il certificato esistenziale al cutoff minimo `2` fornisce discesa entro 16 passi. Dentro, si applica [H]. Con la base finita si ottiene `CarryOverflowNonPersistence`, quindi la convergenza accelerata per induzione ben fondata. La convergenza implica a sua volta la residua **a ogni cutoff**, senza la precedente condizione `1<N₀`: la forza logica è esattamente quella di Collatz, senza abitare l'ipotesi. I risultati validi a cutoff `3` restano disponibili, ma non sono più descritti come il minimo del certificato esistenziale.

## Verifica

- Build diretta e `lake build` completo: zero errori e zero warning.
- **548/548** rapporti pubblici `#print axioms`; nessuna dichiarazione privata.
- Solo `propext`, `Classical.choice`, `Quot.sound`; 8 attributi `simp` e 2 apostrofi inclusi.
- Audit indipendente su tutti i 65536 profili, le 9472 fibre, le soglie e 570 casi piccoli.
- Gate Siege: **PROVED #26**, con `lean`, `model` e `compute`.
- Sciame `smxyubnc8`: sette soluzioni accettate; integrazione completata dal coordinatore.
'''

with (level / "README.md").open("w") as handle:
    for line in template.splitlines():
        if line == "__PARENT_ROWS__":
            for index, row in enumerate(parents, 1):
                handle.write(f"| {index} | {row['parent']} | {row['parent_odds']} | {row['children']} |\n")
        else:
            handle.write(line + "\n")
print(f"Wrote README.md with {len(parents)} parent rows")
