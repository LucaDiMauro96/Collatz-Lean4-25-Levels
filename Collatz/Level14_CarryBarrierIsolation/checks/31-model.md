# CHECK #31 — lettura model indipendente

PASS: nessun gap trovato nella clean copy `checks/31-proof.md`, confrontata con il sorgente integrato. Il coordinatore non è l'autore del componente H; questa è una lettura del modulo consegnato, non una nuova prova scritta dal membro che lo aveva prodotto.

## Quantificatori e premesse

- Il taglio è dimostrato per ogni `n,p`; le ipotesi dispari e `p≥1` compaiono soltanto nel pacchetto richiesto, quindi il risultato generale è più forte ma non più debole del claim.
- `double_zero_blocks_carry_cascade` quantifica `j` dopo `p+2≤j`. Il bound `c*2^p+r<2^(p+2)` necessario a `Nat.testBit_two_pow_mul_add` è dimostrato prima dell'applicazione. Il corollario a due input richiede le premesse su entrambi e l'uguaglianza dei rispettivi `hi/4`.
- La relazione XOR è `bitIslands n+n%2=2*maximalOneRuns n`, con la distinzione pari/dispari corretta. Non c'è identificazione gratuita fra transizioni e run.
- Il teorema finito ha forma `∀n, 3≤n → n<16384 → ∃k, 1≤k ∧ k≤15*size n ∧ P(orbit n k)<P n`. La catena induttiva copre ogni intero e non presuppone minimalità, convergenza o discesa di valore.
- `UniformNegativeDrift` quantifica globalmente `∀n≥3`; la specializzazione non introduce un'istanza di tale ipotesi. La conclusione standard è raggiungere 1 lungo la mappa realmente non accelerata.

## Controlli sui passi critici

1. Nel carry, `lo<q` dà `3lo+1<3q`; non viene usata una falsa disuguaglianza asintotica.
2. Nella barriera, la divisione per quattro elimina `c<4` solo quando `hi=4u`; il controesempio orbitale non contraddice il passo affine e non viene ignorato.
3. Nella chiusura, il punto successivo ha potenziale strettamente minore e positività dimostrata; `acceleratedOrbit_add` concatena correttamente i tempi. La simulazione standard usa un passo per pari e due per dispari.
4. Gli anchor 19, 27 e 850 hanno i tempi e i valori corretti; `27→31` esclude qualunque interpretazione come discesa di valore.
5. Gli assiomi non standard, il drift globale e la convergenza incondizionata non compaiono nelle premesse nascoste o nel corpo delle definizioni.

Nessuna citazione bibliografica esterna sostiene un passo logico: il survey di Lagarias è soltanto contesto. Il claim non risolve un problema aperto e non estende il certificato finito oltre il suo intervallo.
