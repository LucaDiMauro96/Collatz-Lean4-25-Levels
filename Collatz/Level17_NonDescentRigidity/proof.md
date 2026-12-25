# Status — Level 17 Non-Descent Rigidity

**`REFUTED #3. The argument was checked by: lean, model.`**

La clausola del profilo massimo a 27 è falsa: il kernel dimostra `IsFirstDescent 27 59`, ma anche `IsFirstDescent 703 81`, con $81>59$. Il massimo certificato è 81 ai soli input 703 e 1407. Gli altri risultati principali sono dimostrati incondizionatamente `[P]`. La strict universale per $n\ge3,k\ge1$ resta **OPEN** e non viene usata come lemma. Il requisito RSS $<5$ GB è **non soddisfatto**: la sola importazione di Mathlib supera già tale soglia.

## 1. Identità affine

Sia $S(n,k)=cycleOdds(n,k)$. La ricorsione della correzione è $C_0=0$, invariata nei passi pari e $C\mapsto3C+2^k$ in quelli dispari. Per induzione sul tempo, usando $2T(x)=x$ nei passi pari e $2T(x)=3x+1$ in quelli dispari:

$$2^kT^k(n)=3^{S(n,k)}n+C(n,k).$$

La prova è interamente in `Nat`, senza divisioni o sottrazioni nell'invariante. La formula di somma si ottiene induttivamente: un nuovo passo dispari triplica i contributi precedenti e aggiunge $2^k$. Positività e conteggio sono esatti: $C>0\iff S>0$ e $S\le k$.

## 2. Bound sharp della correzione

Il passo pari e quello dispari conservano rispettivamente

$$2^S(C+2^k)\le3^S2^k.$$

Per il passo dispari, il fattore 6 ottenuto dalla ricorsione è esattamente quello necessario a chiudere l'induzione. Da $S\le k$ segue $2^S2^{k-S}=2^k$; cancellando $2^S>0$ si ricava prima $C+2^k\le3^S2^{k-S}$, poi

$$C\le(3^S-2^S)2^{k-S}.$$

La sottrazione esterna è lecita perché $2^S\le3^S$. Anche $k=S=C=0$ è coperto. Se gli ultimi $S$ passi sono quelli dispari, la stessa induzione con uguaglianze dà il caso di uguaglianza geometrica. Un conteggio $S$ identico non basta: le parole `10` e `01` distinguono i due casi.

## 3. Rigidità delle parole modulo $2^k$

Per ogni $M$, da $n\equiv m\pmod{2M}$ segue $T(n)\equiv T(m)\pmod M$: nei casi pari si moltiplica per 2; nei casi dispari si applica la stessa trasformazione affine e si usa la parità condivisa.

Viceversa, da $T(n)\equiv T(m)\pmod{2^k}$ e $n\equiv m\pmod2$ si ottiene $n\equiv m\pmod{2^{k+1}}$. Il caso pari è immediato; quello dispari richiede cancellare 3, coprimo con $2^{k+1}$. Per induzione testa/coda sulla lista cronologica si dimostra quindi l'equivalenza completa, incluso $k=0$.

L'unicità della classe non richiede suriettività su tutte le parole astratte. Sui dati condivisi, `wordOdds` e `wordCorrection` dimostrano che $S$ e $C$ dipendono solo dalla parola. La divisibilità $2^k\mid3^S n+C$ è una riscrittura dell'identità affine.

## 4. Ostruzione archimedea

Dalla non-discesa all'endpoint segue $2^k n\le2^kT^k(n)=3^S n+C$. La forma con sottrazione naturale si ottiene da `Nat.sub_mul`; quella intera per cast esatto. Il criterio con $2\,3^S\le2^k$ e $C<3^S n$ produrrebbe, se l'endpoint non scendesse, la contraddizione

$$2^k n\le3^S n+C<2\,3^S n\le2^k n.$$

L'ipotesi esponenziale esclude $k=0$, quindi $j=k$ è un testimone positivo.

Per $n>0$ si normalizza in `ℚ`:

$$3^S\left(1+\frac{C}{3^S n}\right)=\frac{3^S n+C}{n}=3^S+\frac Cn.$$

Sotto l'identità affine, il confronto non stretto equivale a $n\le T^k(n)$, quello stretto a $n<T^k(n)$ e l'uguaglianza a $T^k(n)=n$. Quindi solo il primo è incondizionato dalla non-discesa. La strict è dimostrata con crescita esplicita o con non-ritorno, mai dal solo argomento archimedeo. A $k=0$ è falsa; a $n=0$ anche la versione non stretta razionale fallisce; la divisione naturale sul ciclo banale dà un ulteriore controesempio.

## 5. Certificato finito

`descentSearch` trasporta `current` e `elapsed`, quindi ogni candidato costa un solo passo. La soundness dimostra che un risultato `some k` è positivo, entro il fuel, una discesa e la prima. I 16 chunk coprono esattamente $3\le n<4096$ e vengono riuniti da un albero bilanciato di intervalli. La specifica generale `FirstDescent` dimostra inoltre unicità del minimo, esistenza del primo evento via `Nat.find`, soundness e completezza della ricerca limitata, e caratterizzazione esatta del risultato `none`.

Ne seguono la finestra $k\le12\,Nat.size(n)$, il massimo 81 e la classificazione dei massimizzatori. Il controesempio a 27 è esplicito: 703 ha prima discesa a 81, quindi 27 non è nemmeno un massimizzatore. La forma unica del rapporto $59/5$ a 27 è soltanto audit numerico indipendente, non un teorema spacciato per [P].

Le istanze estremali aggiungono anche controlli numerici diretti: a 27, $S=37$; a 703 e 1407, $S=51$. Le rispettive identità hanno lati $13258597302978740224$, $1518410829435974243430957056$ e $3036821658871948486861914112$, tutti certificati con riduzione ordinaria.

## 6. Verifiche e non-rivendicazioni

- Solo `import Mathlib`; nessun `sorry`, `admit`, `native_decide`, `opaque`, assioma custom o bypass del kernel.
- 234/234 rapporti `#print axioms` reali con soli `propext`, `Classical.choice`, `Quot.sound`; zero errori/warning nel candidato integrato.
- Due implementazioni Python indipendenti verificano 4093 righe e 545.277 prefissi; il kernel certifica l'intero intervallo finito con 16 chunk.
- Il gate H ha `pass=false` soltanto per RSS: 7,15 GB contro il limite richiesto di 5 GB; la baseline `import Mathlib` è già 6,75 GB.
- **OPEN:** strict universale per $n\ge3,k\ge1$ sotto non-discesa, equivalente a escludere ritorni/cicli non banali.
- **Non affermato:** drift globale, assenza generale dei cicli, convergenza di Collatz o estensione del certificato oltre $n<4096$.
