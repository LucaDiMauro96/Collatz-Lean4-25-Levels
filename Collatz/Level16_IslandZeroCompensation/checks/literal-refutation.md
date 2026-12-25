# Refutazione pulita dell'obiettivo letterale Level 16

La parte 2.3 dell'obiettivo richiede, per ogni blocco `(r,e,m)`, una discesa di `regPotential 3` oppure un accorciamento del prefisso sopra la prima barriera `00`.

Il componente C (#8) definisce il prefisso leggendo i bit dal più significativo e prendendo quelli strettamente sopra il primo `00` interno; `none` indica assenza di barriera e non viene confuso con prefisso vuoto.

Due refutazioni kernel:

1. **Testimone ristretto ai 16 GrowthWitness.** `smallBlockGrowth_descent_or_prefixShortening_iff` dimostra che la disgiunzione fallisce esattamente alle coordinate `(2,1),(2,2),(3,1),(4,1),(4,2)`. A `(2,2,33)`, l'orbita è `131→74`, `regPotential 3` resta 33 e il prefisso resta `[true]`: nessuna delle due alternative.
2. **Testimone generale più forte, senza `none`.** `regularized_growth_and_prefix_lengthening_79_202` dimostra `79→202`, `regPotential 3:34→38`, lunghezza del prefisso `1→2`, valore `1→3`. Quindi sia il potenziale sia il prefisso crescono.

Una sola di queste basta a rendere falsa la congiunzione letterale. Il risultato non afferma che tutti gli altri obiettivi siano falsi: i bounds strutturali, Lyapunov e `c_reg=13` sono considerati separatamente. Il caso A non viene forzato; l'erosione è certificata.
