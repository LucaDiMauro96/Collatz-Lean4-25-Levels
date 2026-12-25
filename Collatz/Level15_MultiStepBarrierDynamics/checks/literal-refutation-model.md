# CHECK della refutazione letterale — lettura model

PASS. Ho letto la clean copy e il sorgente G già ricompilato dal coordinatore. Le quattro proposizioni universali hanno esattamente le stesse definizioni e lo stesso ordine di quantificatori del brief. I casi `n=2` e `(r,m)=(1,1)` soddisfano tutte le premesse richieste; i valori numerici sono corretti. La formula `+e` è refutata a `(n,e)=(2,1)`, quindi la divisibilità e il lower bound non salvano l'enunciato.

Non viene commesso l'errore inverso di dedurre che ogni parte del programma sia falsa: la chiusura `REFUTED` riguarda la congiunzione letterale. Le formule corrette e la chiusura condizionale sono trattate separatamente. La conclusione non usa dati Python come premessa: i controesempi sono teoremi Lean controllati in `checks/adversarial-replay.log`, con soli assiomi standard.
