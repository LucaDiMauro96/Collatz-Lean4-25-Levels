# Ricalcolo indipendente dell'entry #4

Comando:

```text
python3 Collatz/Level18_TransferOperator/work/matrix_audit.py \
  > Collatz/Level18_TransferOperator/checks/matrix-audit.log
```

Esito: `PASS`. Per ogni K=1,...,6, la prima potenza uguale alla matrice uniforme è esattamente K; per K=4,6 le storie sono rispettivamente `[False,False,False,True]` e `[False,False,False,False,False,True]`.

Il programma costruisce `M[i,j]=1/2` se e solo se `j` è uno dei due residui delle controimmagini di `i`, in accordo con `truncMatrix` in Lean. Una prima versione trasposta è stata corretta prima di questo controllo; la proprietà di prima potenza uniforme è invariante per trasposizione, ma i testimoni puntuali no.

Testimone puntuale ricalcolato: nella riga 2 di `M^(K-1)`, la colonna 2 è zero sia per K=4 sia per K=6. Il medesimo fatto è dimostrato in Lean da `truncTransfer_basis_three_at_two` e `truncTransfer_basis_five_at_two`; nella matrice uniforme quella posizione varrebbe rispettivamente 1/16 e 1/64.
