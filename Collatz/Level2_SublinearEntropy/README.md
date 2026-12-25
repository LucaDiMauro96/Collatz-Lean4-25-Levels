# Livello 2 — Contrazione sub-lineare di Korec via entropia

Il modulo [`CollatzSublinearEntropy.lean`](CollatzSublinearEntropy.lean) è
autonomo (`import Mathlib`) e usa il namespace `CollatzSublinearEntropy`.
Dimostra il bound entropico-binomiale, il conteggio esatto dei prefissi di
parità, la stima sub-lineare di Lyapunov, il decadimento esponenziale di
Korec e gli operatori modali diadici. Non contiene una prova della congettura
di Collatz né ipotesi diofantee nascoste.

## Ambito fondazionale

Tutto il modulo vive nel frammento aritmetico interno **$\Delta_{\mathrm{ZFC}}$**
($\Delta_{\mathbb{N}}$): gli enunciati sono teoremi ordinari di ZFC/Lean e gli
unici assiomi riportati da `#print axioms` sono `propext`,
`Classical.choice`, `Quot.sound` o loro sottoinsiemi.

La meta-teoria **$\Delta_{\mathrm{MK}}=\mathrm{MK}+\{\mathrm{ARA},\mathrm{AIR},
\mathrm{ADF}\}$** non viene usata né importata: qui non si assumono classi
proprie, principi di irreversibilità o modelli del multiverso. La distinzione
è di ambito, non un'ulteriore ipotesi del modulo.

## Tabella dei risultati

Legenda: `def` = definizione; `[P]` = dimostrato incondizionatamente in ZFC;
`[C]` = teorema dimostrato con premesse esplicite su esponente/orizzonte;
`[H]` = ipotesi aperta non dimostrata.

| Dichiarazione | Stato | Contenuto |
|---|:---:|---|
| `binaryShannonEntropy` | def | Entropia in unità naturali, zero fuori da `(0,1)`. |
| `binaryShannonEntropy_nonneg` | [P] | `0 ≤ H p` per ogni reale `p`. |
| `binaryShannonEntropy_le_logTwo` | [P] | `H p ≤ log 2`. |
| `binaryShannonEntropy_half` | [P] | `H(1/2) = log 2`. |
| `choose_le_exp_mul_binaryShannonEntropy` | [P] | `choose k j ≤ exp(k H(j/k))`, inclusi `j=0,k` e `k=0`. |
| `sum_upperTail_le_binaryShannonEntropy` | [C] | Per `1/2<c<1`, la somma sulla coda `j≥ck` è al più `(k+1)exp(kH(c))`. |
| `entropyGap`, `binaryEntropyGap` | def | `log 2 - H(c)` nelle due API equivalenti su `[0,1]`. |
| `entropyGap_pos_of_ne_half`, `binaryEntropyGap_pos` | [P] | Positività del gap quando `c≠1/2`. |
| `parityPrefixZModEquiv` | def | `ZMod (2^k) ≃ (Fin k → Bool)`. |
| `card_dyadicBlock_oddCount_eq` | [P] | Esattamente `Nat.choose k j` elementi del blocco hanno `j` passi dispari. |
| `card_realUpperOddTail` | [P] | Conteggio esatto della coda reale tramite `Nat.ceil`. |
| `log_acceleratedOrbit_sub_log_le_sublinear` | [C] | Stima con `S log 3-k log 2+S log(1+1/(3n^θ))`, sotto `n^θ≤T^m(n)` per `m∈Icc 1 k` e `θ≤1`. |
| `thetaKorec`, `beta`, `korecEntropyC` | def | `log3/(2log2)`, `θlog2/log3`, punto medio fra `1/2` e `beta`. |
| `korecEntropyK0` | def | `ceil((beta-korecEntropyC)⁻¹)`, scala che assorbe il `+1` finito. |
| `badBlockFraction_le_requestedEntropyGap_exp` | [C] | Per `thetaKorec<theta<1` e `k≥k₀`, frazione cattiva `≤(k+1)exp(-γ(c)k)`. |
| `korec_dyadic_entropy_exp` | [C] | La stessa stima con denominatore letterale `card(Ico(2^k,2^(k+1)))`. |
| `exists_korecEntropyDecay` | [C] | Esistenza esplicita di `k₀` e `δ=γ(c)>0`. |
| `badBlockFraction_le_exp` | [C] | Seconda prova indipendente, con tasso di Chernoff `korecDelta`, valida per ogni `k`. |
| `tendsto_badBlockFraction` | [C] | Le frazioni cattive tendono a zero. |
| `tendsto_goodBlockFraction` | [C] | Le frazioni con discesa sub-lineare tendono a uno. |
| `BoxQuantDyadic` | def | `p ≤ card{n∈I_k | P n}/2^k`. |
| `BoxAsDyadic` | def | Necessità asintotica per un predicato fisso `P`, come nel brief. |
| `BoxAsDyadicFamily` | def | Variante per `P k`, necessaria quando l'orizzonte `Icc 1 k` dipende da `k`. |
| `exists_boxQuantDyadic_korec` | [C] | Per ogni `p<1`, eventualmente la frazione con discesa in `Icc 1 k` è almeno `p`. |
| `boxAsDyadicFamily_korec` | [C] | Necessità asintotica per la famiglia con orizzonte finito. |
| `boxAsDyadic_korec` | [C] | Per `thetaKorec < θ < 1`, necessità asintotica per `∃m>0, T^m(n)<n^θ`. |
| rigidità diofantea puntuale | [H] | Non dichiarata: appartiene al Livello 3, non è dedotta dalla densità. |

## Metodo Eulero–Gauss–Korec

1. **Eulero.** Nello sviluppo `(p+(1-p))^k=1`, ogni termine nonnegativo è al
   più uno. Con `p=j/k`, prendendo i logaritmi si ottiene il bound esatto sul
   coefficiente binomiale, senza Stirling né approssimazioni.
2. **Entropia.** Per `c>1/2`, `H` è decrescente su `[c,1]`; quindi ogni termine
   della coda superiore ha la stessa maggiorazione `exp(kH(c))`. La divisione
   per `2^k` produce `exp(-γ(c)k)`, con `γ(c)=log2-H(c)>0`.
3. **Gauss.** La biiezione modulo `2^k` e i sottoinsiemi di cardinalità `j`
   danno esattamente `choose k j` prefissi con `j` bit dispari. La traslazione
   `r↦2^k+r` trasferisce il conteggio all'intervallo diadico.
4. **Korec.** La non-discesa forza `βk<S+1`, con `β=θlog2/log3>1/2`.
   Scelto `c` fra `1/2` e `β`, per `k≥ceil((β-c)⁻¹)` si ha `c k<S`.
   I cattivi sono quindi contenuti nella coda entropica rara. Il fattore
   `k+1` è il numero massimo degli indici della coda.

La coda utile è dunque quella con **frequenza dispari alta**. Il parametro
ausiliario `(1-θ)log2/log3` non viene confuso con `β`.

## Verifica

Dalla radice del progetto:

```bash
lake build Collatz
lake env lean Collatz/Level2_SublinearEntropy/CollatzSublinearEntropy.lean
python3 Collatz/Level2_SublinearEntropy/verify.py
python3 Collatz/Level2_SublinearEntropy/checks/recompute.py
```

Esito: **0 errori, 0 warning, 156/156 report assiomatici standard**.
La [tabella completa](VERIFICATION.md) riproduce l'output reale di
`#print axioms`. I test finiti coprono il bound binomiale (`k≤12`), le code,
le fibre diadiche (`k≤8`), Lyapunov (`k≤6`) e un blocco cattivo con `k₀`
effettivo (`θ=0.999`, `k=16,17`).

Per rigenerare il modulo dai componenti verificati:

```bash
python3 Collatz/Level2_SublinearEntropy/work/assemble.py
python3 Collatz/Level2_SublinearEntropy/verify.py
```

## Fonti e attribuzione

- I. Korec, *A density estimate for the 3x+1 problem*, Math. Slovaca 44
  (1994), 85–89.
- R. Terras, *A stopping time problem on the positive integers*, Acta
  Arithmetica 30 (1976), 241–252.
- `azadveersingh/korec-lean`, commit
  `b3ebb745f4d2380c095a05e54d73d9b38e415c64`, Apache-2.0: argomenti su
  residui, funzione generatrice e tilt di Chernoff adattati e riverificati in
  Lean 4.33.1. Entropia, stima sub-lineare, tasso `γ(c)` e interfaccia modale
  sono integrati e verificati in questo modulo.
