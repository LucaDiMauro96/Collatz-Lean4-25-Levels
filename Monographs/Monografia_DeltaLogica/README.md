# Monografia Δ-Logica — Indice generale della collana

Questa cartella contiene i volumi della monografia *Fondamenti e Sviluppi della Δ-Logica*.
La struttura è pensata per essere ordinata, stabile e facile da navigare: ogni volume ha una
cartella propria, con nome che ne dichiara il numero e l'argomento; dentro, i capitoli sono
file separati e il volume completo è un unico `.tex` auto-contenuto con il relativo PDF.

## Volumi

| Cartella | Titolo | Stato |
|---|---|---|
| `Volume_01_Fondamenti_Dinamici_Teoria_Misura_Fragilita_CH/` | Volume I — Fondamenti Dinamici, Teoria della Misura e Fragilità dell'Ipotesi del Continuo | Completo: Capitoli 1–8 e Appendice A compilati (270 pagine) |
| `Volume_02_Logica_Modale_Dinamica_Nomi_di_Forcing/` | Volume II — Modelli Transitivi Interni, Forcing con ℙ-Nomi e Logica Modale Dinamica (ΔML-D) | Completo: Capitoli 1–8 e Appendice B compilati (211 pagine PDF, 199 numerate) |
| `Volume_03_Complessita_Vettoriale_Spettralita_Logica_Quantistica/` | Volume III — Complessità Vettoriale, Spettralità e Logica Quantistica | Completo: Capitoli 1–6 e Appendice C compilati (215 pagine PDF, 203 numerate) |

## Convenzioni di nomi

- Cartelle dei volumi: `Volume_NN_Titolo_Breve_Senza_Spazi/`.
- Capitoli: `Capitoli/Capitolo_NN_Titolo_Breve.tex` (ogni file inizia direttamente con `\chapter{...}`).
- Appendici: `Appendici/Appendice_X_Titolo_Breve.tex` (inserite dopo i capitoli con `\appendix`).
- Stile condiviso del volume: `Stile/Preambolo.tex`, `Stile/Frontmatter.tex`, `Stile/Bibliografia.tex`.
- Versione completa e auto-contenuta: `Volume_NN_Completo.tex` e `Volume_NN_Completo.pdf`.
- Script di assemblaggio: `Stile/assembla_volume.py` (concatena preambolo, frontespizio, capitoli in ordine, appendici e bibliografia).

## Compilazione

Dalla cartella del volume:

```bash
cd Volume_01_Fondamenti_Dinamici_Teoria_Misura_Fragilita_CH
pdflatex Volume_01_Completo.tex   # eseguire due volte
# oppure
lualatex Volume_01_Completo.tex   # eseguire due volte
```

Per rigenerare il file completo dopo aver modificato i capitoli:

```bash
python3 Stile/assembla_volume.py
```

## Convenzioni tipografiche globali (impaginazione dei volumi)

Tutti i volumi della collana riusano lo stesso preambolo tipografico (in ciascun volume, `Stile/Preambolo.tex`) e applicano queste regole:

1. **Impaginazione verticale naturale**: `\raggedbottom` (nessuno stiramento verticale artificiale) e `\usepackage{needspace}`; i titoli di sezione, sottosezione e sottosottosezione sono preceduti da `\needspace{4\baselineskip}` (via `etoolbox`), così non restano orfani a fondo pagina.
2. **Riquadri brevi non spezzabili**: `teorema` e `definizione` sono tcolorbox senza `breakable`; `lemma`, `proposizione` e `corollario` sono racchiusi in una `minipage` non spezzabile (`\BeforeBeginEnvironment`/`\AfterEndEnvironment`).
3. **Riquadri lunghi spezzabili**: solo `intuizione`, `esempio` e `leanbox` usano `breakable`, con `pad at break=3mm`, `lines before break=5`, `before skip=8pt plus 2pt minus 2pt`, `after skip=8pt plus 2pt minus 2pt` (la versione installata di tcolorbox, 6.9.0, non espone il tasto `lines after break`).
4. **Continuità teorema–dimostrazione**: l'ambiente `proof` è ridefinito con `topsep=4pt`; globalmente `\widowpenalty=10000`, `\clubpenalty=10000`, `\displaywidowpenalty=10000`.

## Stato del progetto

- **Volume I**: Capitoli 1 (Preliminari e cambio di paradigma), 2 (Architettura stratificata del multiverso), 3 (Complessità ordinale, irreversibilità e soglie dinamiche), 4 (Medie di Cesàro, stabilità asintotica e attrattori logici), 5 (Teoria della misura e teoria ergodica sul multiverso), 6 (Il teorema principale: fragilità asintotica di CH), 7 (Non-banalità della teoria: il controesempio della parità) e 8 (Il modello non degenere di Bernoulli e la torre cardinale) completi, più l'Appendice A (Mappa completa alla formalizzazione in Lean 4 e guida alla verifica), nel PDF unico (270 pagine PDF, 258 numerate; Appendice A alle pp. 238–256).
- **Volume II**: Capitoli 1 (Modelli transitivi interni nell'universo di Zermelo–Fraenkel), 2 (Il metodo del forcing: ordini, insiemi densi e filtri generici), 3 (Nomi di forcing, interpretazione e generici), 4 (Lemma di verità e teorema di forcing), 5 (Forcing, generici e nomi), 6 (Logica modale dinamica e semantica di Kripke), 7 (Modalità quantitative asintotiche e sintesi di programmi) e 8 (La logica modale del forcing di Hamkins–Löwe, S4.2) completi, più l'Appendice B (Mappa completa ai moduli Lean 4 del Volume II, pp. 179–197), in `Volume_02_Completo.pdf` (211 pagine PDF, 199 pagine numerate; il Capitolo 7 occupa le pp. 147–173, il Capitolo 8 le pp. 174–178).
- **Volume III**: Capitoli 1 (Lo strato analitico Δ-ALM: osservabili, decomposizione spettrale e atomi), 2 (Entropia dinamica di Shannon, non-ricostruibilità e catene di Markov), 3 (Complessità vettoriale, irreversibilità causale e chiralità 2×2), 4 (La gerarchia chirale finito-dimensionale: 3×3, 4×4 e n×n), 5 (Sistemi di Weyl su spazi di Hilbert, ostruzione finita e clock-and-shift) e 6 (Dinamica quantistica aperta, equazione di Lindblad e limite classico) completi, più l'Appendice C (Mappa completa ai moduli Lean 4 del Volume III e sintesi della trilogia, pp. 174–200), in `Volume_03_Completo.pdf` (215 pagine PDF, 203 pagine numerate più il frontmatter i–xii; il Capitolo 6 occupa le pp. 144–173, l'Appendice C le pp. 174–200, la bibliografia le pp. 201–203).
