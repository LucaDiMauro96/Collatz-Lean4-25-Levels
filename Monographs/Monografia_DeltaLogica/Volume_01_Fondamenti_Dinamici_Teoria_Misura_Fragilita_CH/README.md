# Volume I — Fondamenti Dinamici, Teoria della Misura e Fragilità dell'Ipotesi del Continuo

Autore: Luca Di Mauro. Edizione preliminare 2026.

## Contenuto attuale

- `Capitoli/Capitolo_01_Preliminari_Cambio_Paradigma.tex` — Capitolo 1: dalla verità statica ai sistemi dinamici del multiverso.
- `Capitoli/Capitolo_02_Architettura_Stratificata_Multiverso.tex` — Capitolo 2: l'architettura stratificata del multiverso (design modulare, `MetaMultiverse`, `MetaMultiverseTrans`, `AddsReal`, spazio di Baire, `SymbolicMultiverse`, `FaithfulSymbolicMultiverse`, esempi).
- `Capitoli/Capitolo_03_Complessita_Ordinale_Irreversibilita_Soglie.tex` — Capitolo 3: complessità ordinale, irreversibilità, Δ-dipendenza, soglie fragili/emergenti, stabilizzazione, complessità vettoriale e ordine lessicografico.
- `Capitoli/Capitolo_04_Medie_Cesaro_Stabilita_Attrattori.tex` — Capitolo 4: medie di Cesàro, frequenze empiriche, stabilità definitiva, Δ-verità/Δ-falsità, attrattori logici, classificazione dinamica, esempi calcolati a mano.
- `Capitoli/Capitolo_05_Teoria_Misura_Ergodica.tex` — Capitolo 5: spazi di probabilità, σ-algebre, cilindri, misura di Bernoulli, invarianza, ergodicità, mixing, assioma di regolarità asintotica, Birkhoff, tricotomia dinamica, modello di Dirac su ℕ.
- `Capitoli/Capitolo_06_Teorema_Principale_Fragilita_CH.tex` — Capitolo 6: CHMultiverse, CH_iff_canon, HasCHThreshold, chUpperThreshold, ForcingDirectionMultiverseV2, BoundedUnboundedComplexity, dimostrazione di ch_fragile_ae, onestà epistemica e confronto con C*.
- `Capitoli/Capitolo_07_Controesempio_Parita.tex` — Capitolo 7: costruzione della formula di parità, conteggio dei reali, inversioni infinite, assenza di stabilizzazione, frequenza 1/2 lungo la traiettoria identità, frequenze per sequenze periodiche, quattro modelli di confronto.
- `Capitoli/Capitolo_08_Modello_Bernoulli_Torre_Cardinale.tex` — Capitolo 8: misura di Bernoulli su `{0,1}^ℕ` (moneta equa, prodotto infinito, invarianza per shift, mixing, ergodicità), torre cardinale (`CardinalTowerModel`, `towerContinuum`, `towerCcanon`, `towerCH`), soglia fragile `(ℵ₃).ord` sotto `κ = (ℵ_ω).ord`, codifica a salti (`towerJump`, `towerEncode`, infiniti 1 quasi ovunque, due 1 raggiungono κ, dominanza di ogni complessità ammissibile), teorema incondizionato `tower_ch_fragile_ae`, frammento di Birkhoff a soglia (`tower_birkhoff_threshold`, `tower_birkhoff_threshold_ge`), limiti dichiarati del modello (codifica non iniettiva, nessun campo universale di Birkhoff, non modello di ZFC), esercizi e soluzioni.
- `Appendici/Appendice_A_Mappa_Formalizzazione_Lean4.tex` — Appendice A: struttura dei moduli (`DeltaLogicBase`, `ImproveModel`, `DLNonTrivialModel` e gli altri cinque), catena delle importazioni, namespace, distinzione tra dichiarazioni pubbliche e interne, legenda degli stati `[P]`/`[C]`/`[H]`/`def`/`n.f.`, tabelle capitolo per capitolo con identificatore Lean 4, bilancio della formalizzazione, guida alla verifica in VS Code, ipotesi strutturali e limiti dichiarati.
- `Stile/Preambolo.tex` — preambolo comune (pacchetti, tcolorbox, listings Lean 4).
- `Stile/Frontmatter.tex` — frontespizio, Nota Metodologica, indice, Introduzione al Volume.
- `Stile/Bibliografia.tex` — bibliografia essenziale.
- `Stile/assembla_volume.py` — assemblaggio di `Volume_01_Completo.tex`.
- `Volume_01_Completo.tex` — volume completo auto-contenuto (frontespizio + introduzione + Capitoli 1–8 + Appendice A + bibliografia).
- `Volume_01_Completo.pdf` — PDF compilato (270 pagine PDF, 258 numerate; Appendice A alle pp. 238–256).

## Compilazione

```bash
pdflatex Volume_01_Completo.tex   # due volte
lualatex Volume_01_Completo.tex   # due volte
```

## Stato

Il Volume I è completo: Capitoli 1–8 e Appendice A sono scritti e compilati in `Volume_01_Completo.pdf`. L'Appendice A è generata da `Appendici/Appendice_A_Mappa_Formalizzazione_Lean4.tex`; lo script `Stile/assembla_volume.py` inserisce automaticamente il comando `\appendix` prima delle appendici.
