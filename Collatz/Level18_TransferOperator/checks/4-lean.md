# Check Lean dell'entry #4 — mixing finito

Comando eseguito dal coordinatore, in modo seriale e con monitor del RSS:

```text
python3 .scratch/level18/run_bounded.py \
  Collatz/Level18_TransferOperator/work/IntegrationMatrixNext.lean \
  Collatz/Level18_TransferOperator/checks/integration-matrix-next-final.log \
  Collatz/Level18_TransferOperator/checks/integration-matrix-next-final.json \
  8250000000
```

Esito: exit code 0, nessun errore o warning, 75,773664398 s, `child_max_rss_bytes=7685332992`. Il file validato è stato poi installato come `work/MatrixMixing.inc.lean`; `work/IntegrationMatrix.lean` è il medesimo harness validato.

Dichiarazioni verificate:

- `truncMatrix_pow_four : truncMatrix 4 ^ 4 = uniformMatrix 4`;
- `truncMatrix_pow_six : truncMatrix 6 ^ 6 = uniformMatrix 6`;
- `truncMatrix_pow_three_ne_uniform_four : truncMatrix 4 ^ 3 ≠ uniformMatrix 4`;
- `truncMatrix_pow_five_ne_uniform_six : truncMatrix 6 ^ 5 ≠ uniformMatrix 6`.

La dimostrazione usa soltanto `norm_num` e `decide` ordinario su piccoli certificati naturali sparsi. Non usa `native_decide`, assiomi aggiunti o salti del kernel. L'audit completo degli assiomi è una verifica successiva del modulo canonico, non ancora dichiarata qui.
