# Collatz — Livello 5: architettura della frontiera

Modulo autonomo Lean 4/Mathlib con riduzioni costruttive, analisi dei tre gap residui e specifica dei due gradini
finali. **Non dimostra la congettura di Collatz in modo incondizionato.** I sorgenti dei Livelli 1–4 non sono
modificati. Il percorso effettivo del Livello 1 è `Collatz/Level1_TerrasDensity/Standalone/CollatzDeltaErgodic.lean`.

## Catena dei livelli

| Livello | Contenuto effettivo | Stato e frontiera |
|---|---|---|
| **1 — Terras** | Prefissi modulo `2^k`, prodotto di Eulero, Bernoulli e `terras_density` | **[P]** finito/diadiaco; niente discesa puntuale di Lyapunov |
| **2 — Korec** | Entropia binaria e decadimento sublineare `γ(c)`, `BoxAsDyadic` | **[P]** asintotico su blocchi; non implica verità puntuale |
| **3 — Rigidità diofantea** | Identità di Böhm–Sontacchi, `S=1`, riduzione logaritmica | **[P]/[C]**; gap di Baker ed esclusione devono riferirsi allo stesso testimone |
| **4 — Ponte 2-adico** | Torre `ZMod (2^k)`, stati coerenti, immagini naturali, programmi finitari positivi | **[P]/[C]**; chiusura subordinata a tre ipotesi esplicite |
| **5 — Frontier architecture** | Riduzioni A/B, dinamica di `Nat.size`, cassetto finitario, contromodelli e pacchetto L6/L7 | **[P]** riduzioni; **[H]** campi aperti del Livello 6 |
| **6 — Penultimate carry/Baker** | `Level6_PenultimateCarryAndBakerBridge` | **[H]** rigidità, esclusione dei cicli e Lyapunov non sono abitati |
| **7 — Complete Collatz** | `Level7_CompleteCollatzConjecture` | Enunciato finale; segue solo tramite `level6_implies_level7` **[C]** |

## Diagnostica dei tre gap

1. **Rigidità dei prefissi finiti.** Usa il `limsup` della frequenza dei passi dispari **dell'orbita accelerata**.
2. **Lyapunov.** Trasforma quella frequenza bassa in discesa effettiva a tempo positivo. Resta un input separato.
3. **Cicli/riporti.** La vecchia parte binaria ad alta frequenza è automaticamente assente per supporto finito;
   l'input sostanziale è l'esclusione dei cicli positivi non banali.

La raffinata `RefinedFinitaryCarryObstruction` inserisce esplicitamente rigidità accelerata ed esclusione dei cicli.
Non contiene Lyapunov e non viene confusa con la vecchia ostruzione binaria del Livello 4.

## Risultati dimostrati nel modulo

### Dinamica binaria [P]

- `bitLength = Nat.size`; `Nat.size x ≤ L ↔ x < 2^L`.
- Passo pari: `bitLength (acceleratedStep n) = bitLength n - 1`, zero incluso.
- Passo dispari positivo: soltanto `L` o `L+1`.
  Overflow: `2^(L+1) ≤ 3*n+1`; non-overflow: `3*n+1 < 2^(L+1)`. L'uguaglianza è overflow.

### Limitatezza e cassetto [P]

Sono equivalenti:

- `OrbitBounded n`: un bound ordinario su tutti gli iterati;
- `PowerBounded n`: un bound `orbit n m < 2^L`;
- `SizeBounded n`: `Nat.size (orbit n m) ≤ L`;
- `FiniteBitSupport n`: tutti i bit da `L` in poi sono falsi;
- `OrbitHighBitStabilization n`: la stabilizzazione del Livello 4 vale uniformemente dal livello `L`.

Su un'immagine naturale, `StabilizesFrom (natTo2Adic x) L ↔ x < 2^L`. Ogni naturale è quindi finitario; la
stabilizzazione non dà da sola un rango uniforme.

Il cassetto usa `2^L+1` iterati in `Fin (2^L)` e produce `i < j ≤ 2^L`. Con `p = j-i` si ottiene `0 < p`,
`i+p ≤ 2^L` e `acceleratedOrbit (acceleratedOrbit n i) p = acceleratedOrbit n i`. Il bound stretto è necessario,
come mostra il contromodello `cappedSucc`.

### Decomposizione periodica/aperiodica [P]/[H]

Il teorema `refinedCarry_iff_periodic_and_aperiodic` dimostra

```text
RefinedFinitaryCarryObstruction ↔
  PeriodicFinitaryObstruction acceleratedStep ∧ AperiodicHighTailObstruction
```

La componente periodica è equivalente a `OnlyTrivialPositiveCycles`: ogni immagine naturale è finitaria. La
componente aperiodica è il controllo accelerato in `limsup`, non la vecchia frequenza `Nat.testBit`.

Il componente `CollatzLevel5Periodic` contiene anche il ponte affine `Λz=C`, le equivalenze di divisibilità con
positività esplicita, i controesempi `1/5` e `-1`, il teorema `no_heightFreeRank` per correzioni arbitrarie e il
finite-sup per famiglie finite.

### Architettura L6/L7 [C]/[H]

`Level6` ha esattamente tre campi aperti:

- `finitePrefixRigidity`;
- `positiveCycleExclusion`;
- `lyapunovDescent`.

`RefinedCarryLyapunovInput ↔ Level6`. La riduzione `level6_implies_level7` usa:

1. rigidità + Lyapunov → discesa a tempo positivo;
2. induzione ben fondata → boundedness di ogni orbita positiva;
3. ripetizione finita → punto periodico;
4. positività + esclusione dei cicli → arrivo a `1`.

`Level7` è letteralmente `∀ n, 1 ≤ n → ∃ m, acceleratedOrbit n m = 1`. Zero non raggiunge `1`, quindi il dominio
positivo è essenziale.

## Riduzioni valide e barriere

| Implicazione | Esito |
|---|---|
| Refined carry → rigidità | **[P]** proiezione dalla definizione raffinata |
| Refined carry + Lyapunov → boundedness/reaches-one | **[C]** chiusura deterministica |
| Vecchia frequenza binaria zero → rigidità accelerata | **[X]** falso genericamente (`oddStep`, `skipTwo`) |
| Bassa frequenza + nessun ciclo → discesa | **[X]** falso genericamente (`successor`, `doubleShift`) |
| `liminf` basso → `limsup` basso | **[X]** sequenza alternata raw |
| Candidato affine razionale → ciclo naturale | **[X]** `1/5`, `-1`, dati `C` arbitrari |
| Stabilizzazione → rango effettivo uniforme | **[X]** serve un height bound o una famiglia finita |
| Convergenza globale → Lyapunov + cicli banali | **[P]** il tempo di arrivo e la periodicità bastano |
| Convergenza globale → rigidità dei prefissi | Non rivendicata |

## File

- `CollatzFrontierReduction.lean`: modulo autonomo con il solo `import Mathlib`.
- `VERIFICATION.md`: build, assiomi, test, hash e gate.
- `ROADMAP_L6_L7.md`: roadmap in stile TauCeti con dipendenze e ostacoli.
- `SOURCE_AUDIT.md`: audit delle fonti primarie e delle loro limitazioni.
- `proof.md`: argomento e stato Siege.
- `work/components/`: componenti autonomi verificati.
- `checks/`: log, audit `#print axioms` e riepiloghi dei test.

## Riproduzione

Dalla radice del repository:

```bash
lake env lean Collatz/Level5_FrontierArchitecture/CollatzFrontierReduction.lean
lake build Collatz
lake build
python3 Collatz/Level5_FrontierArchitecture/work/generate_axioms.py
lake env lean Collatz/Level5_FrontierArchitecture/checks/Axioms.lean
python3 Collatz/Level5_FrontierArchitecture/work/check_axioms.py
python3 Collatz/Level5_FrontierArchitecture/work/finite_tests.py
```

Per rigenerare il modulo:

```bash
python3 Collatz/Level5_FrontierArchitecture/work/assemble.py
```
