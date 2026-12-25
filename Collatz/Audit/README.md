# Audit trasversali Collatz

Questa cartella raccoglie gli audit numerici e i log precedentemente sparsi nella root del workspace. I file originali sono stati **spostati senza modificarne il contenuto**; `SHA256SUMS` ne registra l'integrità dopo lo spostamento.

Nella working copy Open Math OS restano nella root soltanto configurazione e metadati: `.gitignore`, `CITATION.cff`, `LICENSE`, `LICENSE-DOCS`, `README.md`, `REORGANIZATION.md`, `lake-manifest.json`, `lakefile.toml` e `lean-toolchain`.

## Pubblicazione nel repository GitHub

La cartella è pubblicata come **archivio di provenienza**. Sono inclusi dieci file di audit; `certificate_audit.coordinator.log` resta soltanto nel cloud ed è esplicitamente escluso dal repository perché documenta un errore di esecuzione, non una verifica superata. Otto file inclusi sono duplicati byte-identici di evidenze già presenti nei livelli e due sono aggregati degli stessi dati del Livello 13: questa ridondanza è deliberata e non cambia il riferimento canonico costituito dai `checks/` dei singoli livelli.

| File | Livello e rapporto con le evidenze già pubblicate | Decisione |
|---|---|---|
| `StructuralAudit.json` | Livello 16; copia byte-identica di `work/integration/data/StructuralAudit.json`. | Incluso come archivio di provenienza. |
| `audit-results.json` | Livello 13; aggregato di discesa e one-peak. La parte `descent` coincide con `checks/adversarial-descent-independent.log`, con l'aggiunta di `float_crosscheck`; gli hash one-peak corrispondono alle evidenze già incluse. | Incluso come archivio di provenienza. |
| `certificate_audit.coordinator.log` | Errore: script `audit_certificate.py` non trovato. Non è un certificato né un PASS. | Escludere dalla release; conservare solo per provenienza. |
| `cycle-audit-results.json` | Livello 13; semanticamente identico a `checks/adversarial-cycles-independent.log`. | Incluso come archivio di provenienza. |
| `independent-checks.log` | Livello 11; copia byte-identica di `checks/bit-balance-independent.log`. | Incluso come archivio di provenienza. |
| `independent_audit.json` | Livello 12; copia byte-identica di `work/adversarial_audit.json`. | Incluso come archivio di provenienza. |
| `independent_b_audit.json` | Livello 12; copia byte-identica di `checks/trailing-ones-independent.log` e `work/trailing_one_audit.json`. | Incluso come archivio di provenienza. |
| `one_peak_gaps_2_64.csv` | Livello 13; copia byte-identica di `work/one_peak_gaps_2_64.csv`. | Incluso come archivio di provenienza. |
| `prefix_growth_audit.csv` | Livello 16; copia byte-identica di `work/integration/data/prefix_growth_audit.csv`. | Incluso come archivio di provenienza. |
| `prefix_growth_audit.json` | Livello 16; copia byte-identica di `work/integration/data/prefix_growth_audit.json`. | Incluso come archivio di provenienza. |
| `short_cycle_audit.json` | Livello 13; copia byte-identica di `checks/short-cycles-independent-replay.log`. | Incluso come archivio di provenienza. |

Questa classificazione riguarda la ridondanza dei dati, non la loro validità matematica: le verifiche canoniche restano quelle documentate nei `checks/` dei singoli livelli.
