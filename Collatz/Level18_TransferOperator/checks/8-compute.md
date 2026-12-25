# Ricalcolo del risultato finale #8

Sono stati rieseguiti dal coordinatore:

- `work/matrix_audit.py`: PASS; matrice nella stessa convenzione di Lean e prima potenza uniforme esattamente K per K=1,...,6;
- G `audit.py`: PASS su 127 righe di preimmagini, 10922 dualità su basi, test densi, momento e supporto;
- G `verify_independent.py`: PASS con matrici forward-image e potenze a numeratori interi;
- H `adversarial_audit.py`: PASS su identità falsa, stazionarietà, prime potenze e testimoni di non-contrazione;
- C `audit_c.py`: PASS con identità refutata e mixing esterno per K≤6;
- `checks/verify_release.py`: PASS su 212 dichiarazioni, 212 rapporti standard, 31 controlli, 8725 job e risorse.

I testimoni input=output=2 alle potenze 3 e 5 sono stati ricalcolati dopo aver corretto la trasposizione nel primo audit rapido del coordinatore. Gli script esterni non sostituiscono il kernel: servono a controllare la semantica delle matrici e le scelte dei certificati.
