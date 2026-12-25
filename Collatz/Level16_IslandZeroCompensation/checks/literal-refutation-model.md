# CHECK della refutazione letterale — lettura model

PASS. Ho letto la clean copy e il componente C. La definizione del prefisso è deterministica, MSB-first e richiede un vero `00` interno; `none` non viene trattato come lista vuota. La disgiunzione valutata coincide con quella del brief. `(2,2,33)` soddisfa le ipotesi del GrowthWitness e non dà né discesa né accorciamento. `(r,e,m)=(4,1,5)` soddisfa `r,e≥1`, `Odd 5` e `2∣(3^4*5-1)=404`; l'orbita `79→202` è corretta, il potenziale cresce 34→38 e il prefisso cresce in lunghezza e valore.

La conclusione `REFUTED` riguarda la congiunzione letterale, non l'esistenza di teoremi corretti. La refutazione usa dichiarazioni Lean e log con soli assiomi standard; gli audit Python sono soltanto ricalcoli indipendenti.
