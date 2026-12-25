# Audit indipendente dello swarm sul risultato finale #8

Lo swarm `smy0p78g3` ha usato il modello `moonshotai/kimi-k3.1-pro`. I rapporti accettati dopo riesecuzione e/o build del coordinatore sono:

- m1: preimmagini e coerenza, sorgente riparato byte-identico a quello compilato;
- m2: massa, positività e non-contrazione, sorgente byte-identico a quello compilato;
- m3: valore atteso k/2, frammento incluso byte-per-byte nel modulo;
- m4: supporto finito, 7/7 rapporti standard nella build del componente;
- m7: dualità, integrazione A+B compilata;
- m6: due implementazioni Python esatte, entrambe rieseguite PASS;
- m8: audit matematico/API avversario, rieseguito PASS.

L'audit H non ha trovato un gap nella formulazione corretta: conferma che la premessa di riduzione a `r` è falsa, che `truncTransfer` non è l'identità, che la prima potenza uniforme è K per K≤6 negli audit esterni e che i testimoni K=4,6 non ammettono contrazione uniforme al primo passo. La certificazione Lean del coordinatore copre K=4,6; nessun risultato oltre tale scope è usato per chiudere il goal.
