# Status

**REFUTED #19. The argument was checked by: lean, model.**

Il goal letterale congiunto è falso: invarianza nei passi pari e calo 1, legge dispari `+2`, telescopia senza parità e `c=12` non possono essere tutti consegnati come teoremi `[P]`. Le formule corrette e i risultati sostitutivi sono dimostrati separatamente. Il replay diretto e le build Lake sono completati: `lake build Collatz` con 8722 job e `lake build` con 8734 job, zero errori/warning; 418/418 rapporti con soli assiomi standard.

# Dimostrazione e frontiera

## 1. Passi pari e telescopia

Le ricorrenze little-endian danno `popCount(2m)=popCount m` e `bitIslands(2m)=m.bodd.toNat+bitIslands m`; per `m≠0`, `size(2m)=size m+1`. Quindi

$$P(m)+1+(m\bmod2)=P(2m).$$

Il caso `n%4=0` conserva le isole e fa calare `P` di 1; il caso `n%4=2` rimuove un'isola e fa calare `P` di 2. A `n=2`, le richieste letterali falliscono: `I2=2`, `I1=1`, `P2=5`, `P1=3`.

Per `m≠0,e≥1`, induzione sul numero di zeri aggiunti dà

$$P(m)+e+(m\bmod2)=P(m2^e).$$

Tutti i quozienti intermedi tranne l'ultimo sono pari. La versione senza parità vale se e solo se il quoziente finale è pari; con quoziente dispari il calo è `e+1`. A `(n,e)=(2,1)`, `P1+1=4≠5=P2`.

## 2. Run dispari

Per `m>0`, `2^(r+1)m-1=2(2^rm-1)+1`, senza errori da sottrazione troncata. Il primo bit uno aggiunto crea una transizione, i successivi no. Per `r≥1` e `Odd m`:

$$I(2^rm-1)=I(m-1)+1,\qquad P(2^rm-1)=P(m-1)+2r+1.$$

In particolare `I(2^r-1)=1`. La legge richiesta `+2` è falsa per ogni coppia ammissibile.

## 3. Blocchi e differenza firmata

L'identità di un passo `T(2^(r+1)m-1)=2^r(3m)-1` prova per induzione `T^r(2^rm-1)=3^rm-1` per ogni `r,m`; `m=0` è soltanto l'identità troncata `0=0`. Anche `T^e(2^eq)=q`. Se `2^e∣3^rm-1`, la composizione dà l'endpoint richiesto.

Per `N=3^rm-1` e `q=N/2^e`, il telescopio corretto dà `P(q)+e+q%2=P(N)`. Con la formula del run iniziale segue, in `Int`,

$$\Delta P=P(N)-P(m-1)-(2r+e+1+(q\bmod2)).$$

`blockPotentialChange_sign` confronta `P(N)-P(m-1)` con la soglia `2r+e+1+(q%2)`: maggiore, uguale o minore dà rispettivamente crescita, zero o calo. Non viene usata sottrazione naturale come differenza firmata.

I residui per `1≤r,e≤4` sono `1,3,3,11; 1,1,1,9; 1,3,3,3; 1,1,1,1` modulo `2^e`, con prova iff per `m>0`. Ognuno ammette tutti e tre i segni tramite 48 testimoni espliciti, quindi il residuo non classifica il segno. Il caso `m=0` resta un controesempio: differenza reale 0 contro formula `−4` a `r=e=1`.

## 4. Doppio zero

L'associatività della divisione naturale dà `hasDoubleZeroAt(n/2,p) ↔ hasDoubleZeroAt(n,p+1)` per ogni `n`. Il caso con `Even n` è un corollario; `n=9` mostra che la parità non serve. `n%8=0` equivale alle barriere ai tagli 0 e 1. La divisibilità per `2^(p+2)` è sufficiente ma non necessaria, perché la definizione include zeri oltre il MSB. Persistenza nella stessa posizione e monotonia sono false a `n=4,p=0`.

## 5. Certificato `c=13`

A `n=31`, il kernel esclude ogni calo per `1≤k≤61`; a `k=62`, il valore è 10 e `P=10`. Quindi `c=12` è falso sia sull'intervallo sia globalmente.

I 256 chunk verificano ogni testimone con `decide`. Le prove per intervalli e il dispatch `n/256` coprono tutti i 65.533 input. `finite_c13` è il teorema kernel sull'intervallo. `finite_c13_isLeast` segue perché `c≤12` darebbe a 31 un testimone in `[1,60]⊆[1,61]`, contraddicendo `n31_first_drop`.

Gli audit Python/C++ confermano tutti i primi tempi, l'unico fallimento `c=12` a 31 e il massimo primo tempo 133 a 45127. Questa minimalità esterna non è una premessa del teorema kernel, e il risultato non è un bound globale.

## 6. Chiusura condizionale e limite dell'interfaccia

Da `BoundedBarrierPotentialDrop c`, induzione forte su `P` dà convergenza accelerata: i casi 1 e 2 sono immediati; per `n≥3`, il punto successivo ha potenziale minore e resta positivo. L'orbita standard raggiunge ogni punto accelerato con uno o due passi standard, quindi seguono entrambe le congetture condizionate.

Il predicato Level 12 ha invece `bitPotential α β n=α*size n+β*popCount n` e parametri `α,β,c≥1`; una seconda induzione dà le stesse conclusioni condizionali. A `27→31`, `P` scende 12→11, ma il potenziale Level 12 aumenta di `β`: il riuso dello stesso testimone è impossibile. Non viene affermata un'implicazione globale non dimostrata fra i due drift, né Collatz incondizionato.

## 7. Verifica e controlli

I log e i dati sono in `checks/`; componenti e assembler in `work/integration/`. La tabella completa degli assiomi è in `VERIFICATION.md`. Python e C++ sono audit indipendenti, non sostituti del kernel. Il gate `REFUTED #19` riguarda la congiunzione letterale; non dichiara false le formule corrette né chiude il drift globale.
