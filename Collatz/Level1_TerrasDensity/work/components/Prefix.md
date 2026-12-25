# Direzione A — prefissi di parità e residui modulo `2^k`

## Risultato

`CollatzParityPrefix.lean` è un modulo Lean 4/Mathlib autonomo, compilato con
Lean 4.33.1, che dimostra la biiezione di Terras finita richiesta nella Sezione
1.4 e la conseguente distribuzione uniforme finita della Sezione 4.2.
Non contiene `sorry`, `admit`, `native_decide` o assiomi custom.

Per ogni `k : ℕ` (quindi in particolare per `k ≥ 1`), con
`parityPrefix k n j = oddBit (acceleratedStep^[j.val] n)`, sono dimostrati:

| Dichiarazione | Riga | Stato | Contenuto |
|---|---:|---|---|
| `acceleratedStep_modEq_of_modEq_two_mul` | 55 | [P] | Il passo accelera una congruenza da `2*M` a `M`. |
| `modEq_two_pow_succ_of_acceleratedStep_modEq` | 78 | [P] | Risalita a `2^(k+1)`, usando il primo bit e cancellando `3`. |
| `parityPrefix_mod` | 107 | [P] | `parityPrefix k (n % 2^k) = parityPrefix k n`. |
| `parityPrefix_eq_of_modEq` | 130 | [P] | Il prefisso dipende solo dal residuo. |
| `parityPrefix_fin_injective` | 137 | [P] | Iniettività sui rappresentanti in `Fin (2^k)`. |
| `parityPrefix_eq_iff_modEq` | 181 | [P] | Uguaglianza dei prefissi iff congruenza modulo `2^k`. |
| `parityPrefix_fin_bijective` | 194 | [P] | Biiezione `Fin (2^k) → (Fin k → Bool)`. |
| `parityPrefixFinEquiv` | 201 | [P] | La stessa biiezione come `Equiv`. |
| `zmodPrefix_bijective` | 235 | [P] | Biiezione su `ZMod (2^k)`. |
| `parityPrefixZModEquiv` | 243 | [P] | `ZMod (2^k) ≃ (Fin k → Bool)`. |
| `zmodPrefix_natCast` | 219 | [P] | Compatibilità con i rappresentanti naturali. |
| `card_range_parityPrefix_eq` | 260 | [P] | Ogni fibra in `Finset.range (2^k)` ha cardinalità `1`. |
| `uniform_parityPrefix_probability` | 279 | [P] | La probabilità razionale di ogni parola è `(1/2)^k`. |

## Idea della prova

1. Se `n ≡ m [MOD 2*M]`, i due input hanno la stessa parità. Separando i casi
   pari/dispari si ottiene `T n ≡ T m [MOD M]`; nel caso dispari si usa che
   `3*n+1` e `3*m+1` sono pari.
2. Viceversa, se i primi bit coincidono e `T n ≡ T m [MOD 2^k]`, si risale a
   `n ≡ m [MOD 2^(k+1)]`. Nel caso dispari si cancella il fattore `3`, coprimo
   con `2^(k+1)`.
3. La prima implicazione dà per induzione `parityPrefix_mod`. Per l'iniettività,
   il bit iniziale dà la parità comune e la coda del prefisso permette di
   applicare l'ipotesi induttiva ai passi accelerati ridotti modulo `2^k`.
4. Dominio e codominio hanno cardinalità `2^k`; quindi iniettività implica
   biiezione. Il passaggio a `ZMod` usa il rappresentante canonico `ZMod.val`.
5. Biiezione implica una sola fibra per parola, da cui la probabilità uniforme.

## Verifica effettivamente eseguita

Dalla directory `.ultramath/smxx688e6/m1/`:

```bash
lean CollatzParityPrefix.lean 2>&1 | tee verification-output.txt
python3 check_prefix.py | tee numerical-check.txt
rg -n '\b(sorry|admit|native_decide|axiom)\b' CollatzParityPrefix.lean
lean --version
```

Il primo comando è terminato con exit status `0` (solo due warning di stile su
`letI`); il secondo con exit status `0`; la ricerca non ha prodotto corrispondenze.
La versione effettiva è `Lean 4.33.1`. Il test Python verifica esaustivamente
`k=0..8`, ma è soltanto un controllo numerico supplementare: la prova è quella Lean.

### Output degli assiomi

Tutti i 23 comandi `#print axioms` sono nel modulo e il loro output reale è in
`verification-output.txt`. In forma esatta, salvo il ritorno a capo tipografico:

| Dichiarazioni | Output |
|---|---|
| `oddBit_eq_decide` | `does not depend on any axioms` |
| `parityPrefix_zero` | `[Quot.sound]` |
| `parityPrefix_apply_zero`, `parityPrefix_apply_succ` | `[propext]` |
| `parityPrefix_succ` | `[propext, Quot.sound]` |
| Tutte le altre dichiarazioni sottoposte a `#print axioms` | `[propext, Classical.choice, Quot.sound]` |

Non compare `sorryAx` né alcun altro assioma.

## Limiti e riuso

Il file dimostra soltanto la codifica finita e la legge uniforme dei prefissi.
Non deduce Birkhoff, la densità asintotica di Terras, discesa lungo orbite
intere o la congettura di Collatz. In particolare non colma il gap tra un
risultato quasi ovunque sullo spazio simbolico e un risultato sugli interi.

Le definizioni `acceleratedStep`, `oddBit`, `parityVector` coincidono con quelle
della base F/m4. In integrazione si possono omettere queste tre copie e
conservare `parityPrefix` e tutti i lemmi successivi.
