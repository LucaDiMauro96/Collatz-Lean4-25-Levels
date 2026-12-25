# Lettura del claim #11

Tipo: `self`, non indipendente.

Ho letto la copia pulita `checks/11-proof.md` contro `problem.md` e i tipi elaborati. Il claim è una riduzione
architetturale, non una prova di Collatz. Le tre ipotesi aperte restano campi di `Level6` e argomenti espliciti
della chiusura.

## Casi e quantificatori controllati

- `n = 0`: passo pari con sottrazione troncata, supporto vuoto, `L = 0`; zero è periodico e non raggiunge `1`.
- `n = 1`: `Level7` ammette il tempo zero; `StrictDescent` da `n > 1` richiede tempo positivo.
- `n = 1,5`: uguaglianza nell'overflow; `<` non può sostituire `≤`.
- `n = 2^L`: ha taglia `L+1` e bit `L` vero, quindi il cassetto richiede `< 2^L`.
- `Λ < 0`, `Λ > 0` senza divisibilità, correzione arbitraria e famiglia finita: distinti correttamente.
- `liminf` binario, `limsup` accelerato, medie raw e medie di Cesàro: non identificati.
- Testimone periodico: equazione, correzione, gap e parity realization restano sullo stesso dato, non su soluzioni
  affini arbitrarie.

## Dipendenze

La prova del cassetto usa `2^L+1` valori in `Fin(2^L)` e ottiene `i+p ≤ 2^L`, non solo una ripetizione non
quantificata. La stabilizzazione inversa usa `Nat.size x`. L'induzione di boundedness usa davvero `T^k(n)<n` e
positività del prefisso. La conversa da convergenza a cicli usa periodicità per portare il raggiungimento di `1`
all'indice `(k+1)p-k`, quindi all'orbita di `1`.

Non trovo un gap nella copia pulita. Non viene affermata l'abitabilità dei campi [H], né una riduzione da binary
carry a rigidità accelerata, né una prova da densità a Lyapunov, né un rango effettivo universale. La verifica
kernel e la revisione esterna sono registrate separatamente.
