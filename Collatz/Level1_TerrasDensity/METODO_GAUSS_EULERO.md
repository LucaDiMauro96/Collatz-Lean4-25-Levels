# Nota metodologica Gauss–Eulero (15 righe)

1. Gauss: una congruenza modulo `2^(k+1)` scende, tramite il passo accelerato, a una modulo `2^k`.
2. Uguaglianza del primo bit e cancellazione di `3`, coprimo con `2^(k+1)`, permettono la risalita.
3. Per induzione segue la biiezione `ZMod (2^k) ≃ (Fin k → Bool)`: ogni parola ha una sola fibra.
4. Quindi la scelta uniforme dei residui ha esattamente la legge `(1/2)^k` dei cilindri di Bernoulli.
5. Eulero: il prodotto telescopico dà `T^N(n) = n·3^S_N·2^(-N)·P_N`, con `P_N` correttivo esatto.
6. I logaritmi danno `Δlog ≤ S_N log 3 - N log 2 + C_N`, e `C_N ≤ N/3` perché ogni iterato è `≥1`.
7. A `θ=log2/log3` il termine principale si annulla (`3^θ=2`), ma il maggiorante `N/3` resta positivo.
8. Perciò la stima ingenua non prova la discesa puntuale: controlla il coefficiente, non tutto l'affine.
9. Per la densità si usa invece `T(x)≤7x/4` quando `x≥2` è dispari; ai pari `T(x)=x/2`.
10. Senza discesa, `S_N/N>11/20`, poiché `(11/20)log(7/2)-log2<0` (`7^11<2^31`).
11. La legge forte dà media `1/2` quasi ovunque; su una probabilità ciò implica convergenza in misura.
12. Gli eventi `>11/20` hanno quindi misura→0, e la biiezione dei prefissi dà `terras_density` in ZFC.
13. Questo chiude il Livello 1 **di densità**, non la discesa di ogni singolo intero.
14. Gli interi nello spazio di Cantor sono un insieme numerabile di misura zero: qui sta l'ostruzione.
15. Il Livello 4 richiede rigidità su quell'insieme nullo; servono ipotesi esplicite, non Birkhoff da solo.
