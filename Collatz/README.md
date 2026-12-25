# Collatz — formalizzazione per livelli

La cartella è organizzata per dipendenze matematiche e stato delle dimostrazioni.

- [`Level1_TerrasDensity/`](Level1_TerrasDensity/): codifica dei prefissi,
  prodotto di Eulero, misura di Bernoulli e `terras_density`; comprende il
  modulo autonomo, la verifica di 159 dichiarazioni e il resoconto dei limiti
  del teorema puntuale.
- [`Level2_SublinearEntropy/`](Level2_SublinearEntropy/): entropia binaria,
  code binomiali e contrazione sub-lineare di Korec, con gli operatori modali
  diadici. Il modulo completo e le 156 verifiche assiomatiche sono nel README
  e nella tabella di verifica locali.
- [`Level3_DiophantineRigidity/`](Level3_DiophantineRigidity/): equazione dei cicli, riduzione logaritmica e rigidità condizionata. Il modulo
  completo, le 116 verifiche e la separazione [P]/[C]/[H] sono documentati localmente.

I collegamenti `Standalone/`, `VERIFICATION.md`, `proof.md`,
`METODO_GAUSS_EULERO.md` e `verify.py` nella radice di `Collatz/` preservano i
vecchi percorsi del Livello 1. Il target Lake usa i nuovi percorsi reali.

```bash
lake build Collatz
lake env lean Collatz/Level2_SublinearEntropy/CollatzSublinearEntropy.lean
lake env lean Collatz/Level3_DiophantineRigidity/CollatzDiophantineRigidity.lean
```
