# Refutazione pulita dell'obiettivo letterale

L'obiettivo congiunto in `problem.md` è falso perché contiene identità universali contraddette da teoremi kernel del componente G (#16).

1. `requested_even_bitIslands_invariance_refuted` dimostra
   `¬∀n, Even n → bitIslands(n/2)=bitIslands n` usando `n=2`: il lato sinistro specializzato è `bitIslands 1=1`, il destro è `bitIslands 2=2`.
2. `requested_even_potential_drop_one_refuted` dimostra
   `¬∀n, Even n → P(n/2)+1=P n` usando ancora `n=2`: `P(2/2)+1=3+1=4`, ma `P2=5`.
3. `requested_odd_run_plus_two_refuted` dimostra che la legge dispari `+2` fallisce a `(r,m)=(1,1)`: `bitIslands(2^1*1-1)=bitIslands 1=1`, mentre `bitIslands(1-1)+2=2`.
4. `requested_power_potential_law_refuted` dimostra che `2^e∣n` e `2^e≤n` non implicano `P(n/2^e)+e=P n`: a `(n,e)=(2,1)`, il primo lato è 4 e il secondo 5.

Un solo controesempio basta a refutare la congiunzione; qui ce ne sono quattro indipendenti. La versione corretta del passo pari è `P(n)+1+n%2=P(2n)` per `n>0`, e quella telescopica è `P(q)+e+q%2=P(2^e*q)` per `q>0,e≥1`. Il run dispari corretto è `bitIslands(2^r*m-1)=bitIslands(m-1)+1` per `r≥1`, `Odd m`.

Questa chiusura non dice che le altre parti dell'obiettivo siano false e non sostituisce i teoremi corretti: afferma soltanto che il pacchetto letterale non può essere consegnato come un insieme di teoremi `[P]`.
