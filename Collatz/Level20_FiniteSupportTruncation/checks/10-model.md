# Audit indipendente dello swarm sul risultato finale #10

Lo swarm `smy1f466l` ha usato `moonshotai/kimi-k3.1-pro`. Sette soluzioni sono state accettate dopo riesecuzione/build:

- m8: programma inverse-prefix e tabelle complete, confermate anche da un enumeratore diretto del coordinatore;
- m4: affine identity e cattura quasi-ribelle;
- m6: semantica ReachesOne/NeverReachesOne e code;
- m1: costruzione Nat.find del controesempio minimale;
- m2: audit indipendente completo;
- m5: supporto, anelli e partizione;
- m7: decomposizione formale e caso zero.

Il lavoro F ha fornito l'architettura di release e l'audit avversario. Le due direzioni che inizialmente fallivano elaborazione sono state corrette e ripresentate byte-identiche alle copie compilate. L'audit conferma che QuasiRebel non implica Rebel, che zero è ribelle solo a k=0 e che il controesempio minimale è condizionato a NeverReachesOne. Nessuna affermazione globale di Collatz o extrapolazione oltre k=12 viene fatta.
