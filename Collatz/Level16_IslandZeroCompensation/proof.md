# Status — Level 16 Island/Zero Compensation

**`REFUTED #11. The argument was checked by: lean, model.`**

Il gate certifica che l'obiettivo letterale congiunto è falso. Il caso A, un invariante globale di compensazione, non è stato ottenuto. Il caso B è dimostrato: i candidati invarianti erodono in controesempi espliciti verificati dal kernel. Le proposizioni corrette restano dimostrate; la chiusura di Collatz è soltanto condizionale a un drift globale esplicito e non abitato. Il risultato $c_{\mathrm{reg}}=13$ vale esclusivamente su $3\le n<65536$.

## 1. Enunciati strutturali

Si pongono $Z(n)=Nat.size(n)-Nat.popCount(n)$ e $I(n)=Nat.popCount(n\mathbin{\mathtt{XOR}}(n\gg1))$. La ricorrenza binaria per `Nat.bit` dà la semantica puntuale delle transizioni e, per induzione con `Nat.binaryRec'`, le disuguaglianze sharp

$$I(n)+n.bodd.toNat\le2\,Nat.popCount(n),\qquad
I(n)\le2Z(n)+n.bodd.toNat.$$

Ne seguono il bound richiesto con $+2$ e quello più forte con $+1$. Il pigeonhole usa la stessa induzione: se i due bit bassi sono zero si sceglie $p=0$; altrimenti l'ipotesi passa alla coda binaria e il testimone si solleva da $p$ a $p+1$. La condizione $p<Nat.size(n)$ resta interna. Il caso zero è escluso e il caso un bit non soddisfa l'ipotesi. Il risultato vale già con $Z\ge I$, quindi anche con $Z\ge I+1$.

## 2. Bilancio firmato e refutazione della compensazione

Le differenze sono definite dopo il cast a `Int`, così nessuna sottrazione naturale tronca il segno. Da $Z(n)+Nat.popCount(n)=Nat.size(n)$ e da `ring` seguono

$$\Delta P=\Delta Z+2\Delta popCount+\Delta I,$$
$$\Delta R_w=w\Delta Z+(w+2)\Delta popCount+\Delta I.$$

Questo è tutto ciò che la compensazione formale consente. A $35\to53$, $\Delta I=2$ ma $\Delta Z=-1$; dunque la legge universale $\Delta I=2\Rightarrow\Delta Z\ge1$ è falsa. Le 16 orbite GrowthWitness sono controllate singolarmente con riduzione ordinaria. I soli casi $\Delta I=2$ hanno $\Delta Z=0,-3,+1$, quindi la restrizione non salva la legge.

Il caso $(1,4,116507)$ è certificato con orbita $233013\leadsto21845$ in cinque passi e valori $(I,Z,P,R_3)=(9,8,37,83)\to(15,7,38,76)$. Le cifre non canoniche fornite inizialmente sono negate da un teorema separato, non sostituite silenziosamente.

## 3. Prefisso e caso B

`bitsBeforeDoubleZero` percorre la lista MSB-first e restituisce i bit prima della prima coppia `false,false`. L'`Option` distingue assenza da prefisso vuoto. La lunghezza, il valore MSB-first e la relazione di accorciamento hanno definizioni riducibili; `prefixShortens` è falso se uno dei due prefissi non esiste.

Le 16 coppie di potenziali e di lunghezze sono certificate. Il teorema `smallBlockGrowth_descent_or_prefixShortening_iff` caratterizza i successi come il complemento dei cinque fallimenti $(2,1),(2,2),(3,1),(4,1),(4,2)$. A $(2,2,33)$ potenziale e prefisso restano costanti. Inoltre $79\to202$ fa crescere sia il potenziale ($34\to38$) sia il prefisso (lunghezza $1\to2$, valore $1\to3$). Questi teoremi dimostrano il caso B, senza trasformarlo in un invariante globale.

## 4. Passi pari e principio di Lyapunov

Le leggi esatte per raddoppio, dimezzamento e XOR danno, per quoziente non nullo,

$$R_w(n/2)+w+(n/2)\%2=R_w(n).$$

Il termine di parità è indispensabile: il calo è $w$ o $w+1$. Per $w\ge3$, `omega` ricava il calo minimo $w-1\ge2$; teoremi distinti refutano l'uguaglianza $w-1$ e la formula senza l'ipotesi di quoziente non nullo.

Per ogni $\Phi:\mathbb N\to\mathbb N$, `BoundedPotentialDrop` richiede globalmente un calo positivo entro il budget dichiarato. L'induzione forte su $\Phi(n)$ tratta direttamente 1 e 2; per $n\ge3$ concatena il testimone del calo con l'ipotesi induttiva, usando positività dell'orbita. Ogni passo accelerato è simulato da uno o due passi standard. Le due formulazioni di Collatz seguono quindi solo come conclusioni condizionali.

## 5. Certificato finito e minimalità

`RegDropWithin c n` esistenzializza un tempo positivo entro $c\,Nat.size(n)$ con calo stretto di $R_3$; `RegWorks c` lo richiede per tutto l'intervallo finito $3\le n<65536$.

I 65.533 testimoni espliciti sono divisi in chunk da 253–256 elementi. Ogni ramo usa due `decide` ordinari: appartenenza al budget e disuguaglianza del potenziale. Un dispatch su $n/256$ copre tutti i chunk. Quindi `finite_reg_c13` è kernel-checked.

Per la minimalità, se $c<13$ allora $c\le12$. La monotonia del budget trasformerebbe `RegWorks c` in `RegWorks 12`, contraddicendo il fallimento kernel a 31. Unitamente al certificato $c=13$, ciò dimostra `finite_reg_c13_isLeast`. Non serve affermare in Lean l'earliestness di tutte le righe.

Python ricalcola ogni primo tempo in ordine crescente e una seconda implementazione bitwise verifica tutti i non-drop precedenti. I risultati sono: fallimenti di $c=12$ solo a 27 e 31; primi drop $27\to20$ a 64 e $31\to20$ a 61; massimo primo tempo 132 a 45127; massimo rapporto $64/5$. L'earliestness dell'intero CSV è un audit esterno; quella di 27 e 31 è anche dimostrata in Lean.

## 6. Verifiche e limiti

- Il modulo installato ha solo `import Mathlib`, `warningAsError true`, nessun costrutto vietato e nessun assioma custom.
- La build integrata dello swarm ha 423/423 rapporti `#print axioms` con soli assiomi standard, zero errori/warning.
- Il coordinatore ha rieseguito l'audit E su tutti i 65.533 testimoni e verificato hash, chunk, dispatch e minimalità logica.
- Un ricalcolo separato ha confermato i 16/16 moltiplicatori Level 15, i tre esiti $\Delta Z=0,-3,+1$, i cinque fallimenti del prefisso e i valori della riga 116507.
- La build diretta, le build Lake e l'audit del modulo importato sono registrati in `checks/`; la tabella completa degli assiomi è in `VERIFICATION.md`.
- I log e i dati originali sono preservati in `work/integration/`; assembler e manifest sono idempotenti.

**Non affermato:** drift globale, bound globale del primo calo, esistenza di un invariante di compensazione, convergenza incondizionata di Collatz. L'earliestness completa del CSV resta un controllo numerico, non un teorema Lean globale.
