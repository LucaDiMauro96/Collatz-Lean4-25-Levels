# Controllo da altri modelli del claim #17

Tipo: `model` per i componenti matematici non scritti dal coordinatore; il modulo integrato è stato poi
rielaborato e verificato dal kernel. Lo swarm `smxxc14uh` usa `moonshotai/kimi-k3.1-pro`, sei direzioni
distinte, ed è terminato `solved` dopo sei verdetti di accettazione.

- `m1`: residuo di Eulero–Lagarias, unicità dei prefissi, proiezioni e inversione; ricompilazione personale e 14
  report standard.
- `m2`: ponte affine/periodico e realizzazione delle parità; letti entrambi i file, ricompilati con
  `warningAsError`, 36 report standard. Controllato in particolare il meccanismo numeratore dispari/denominatore
  pari.
- `m3`: programmi finiti, equivalenza modale e frequenza zero; 28 report standard. La sua ostruzione debole non è
  stata confusa con la forte ipotesi su coda e cicli.
- `m4`: discesa ben fondata, bounded → periodico → reaches-one e chiusura condizionata; 19 report standard.
- `m5`: stati coerenti, iniezione naturale, dinamica e caratterizzazione mediante tutta la coerenza; 18 report
  standard.
- `m6`: audit indipendente e integrazione; ricompilati `Level4Audit.lean` e `Level4Integration.lean`, 20 report
  standard. Controllati ZMod 1, `1/5`, Λ negativo, successor, modalità e uso dello stesso testimone intero.

L'audit ha impedito due errori di integrazione: identificare uno stato periodico con il residuo di una parola
arbitraria e identificare parità accelerata con cifre binarie. Il secondo punto è stato reso ancora più preciso
nel modulo finale: `binaryBits` usa `Nat.testBit` all'indice `j`, non il residuo modulo due.

Questo controllo da altri modelli copre i componenti e i contromodelli. Non viene presentato come una revisione
indipendente di ogni wrapper scritto successivamente dal coordinatore; quei wrapper e il modulo completo sono
coperti dal controllo `lean` in `checks/8-lean.md` e dalla lettura dichiaratamente non indipendente in
`checks/8-read.md`.


## Correzione del dominio dopo il claim ritirato

Il controllo successivo del coordinatore ha trovato un caso non coperto dal wrapper: zero è finitario e ha periodo
positivo, quindi la forte ostruzione non può quantificare su tutti i finitari. Il nuovo claim restringe il dominio
a `IsPositiveFinitaryProgram`, coerentemente con l'ipotesi positiva già presente nella chiusura deterministica.
La correzione è controllata dal nuovo teorema kernel `nontrivialPeriodic_zero`, dal test
`all_finitary_cycle_exclusion_false` e dalla ripetizione completa della build e dell'audit. Non si attribuisce ai
membri dello swarm una revisione di questa correzione successiva.
