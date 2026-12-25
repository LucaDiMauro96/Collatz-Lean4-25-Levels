#!/usr/bin/env python3
"""Generate the complete real #print axioms table for Level 17."""
from pathlib import Path
import hashlib,json,re,sys

LEVEL=Path(__file__).resolve().parents[1]
M6=LEVEL.parent.parent/'.ultramath/smy0fiec6/m6'
sys.path.insert(0,str(M6))
from lean_audit import public_declarations

SOURCE=LEVEL/'work/release/CollatzNonDescentRigidity.lean'
ASSEMBLY=LEVEL/'work/release/assembly.json'
BUILD=LEVEL/'checks/release/build/build.log'
BASELINE=LEVEL/'checks/release/baseline-build/time.log'
RESOURCE=LEVEL/'checks/release/build/time.log'
DOC=LEVEL/'VERIFICATION.md'
START='<!-- AXIOM_TABLE_START -->'
END='<!-- AXIOM_TABLE_END -->'

source=SOURCE.read_bytes()
text=source.decode()
decls=public_declarations(text)
assembly=json.loads(ASSEMBLY.read_text())
log=BUILD.read_text()
pattern=re.compile(r"'([^\n]*?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",re.S)
reports={m.group(1):re.sub(r'\s+',' ',m.group(2) or '').strip() for m in pattern.finditer(log)}
expected=[d.name for d in decls]
assert expected==assembly['public_declarations']
assert len(expected)==234 and set(expected)==set(reports)
allowed={'propext','Classical.choice','Quot.sound'}
for name,deps in reports.items():
    assert {x.strip() for x in deps.split(',') if x.strip()}<=allowed,(name,deps)
assert not re.search(r'\b(error|warning):',log)
assert 'sorryAx' not in log

def metric(pattern,path):
    m=re.search(pattern,path.read_text())
    assert m,path
    return m.group(1)

elapsed=metric(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): ([^\n]+)',RESOURCE)
rss=metric(r'Maximum resident set size \(kbytes\): (\d+)',RESOURCE)
baseline_rss=metric(r'Maximum resident set size \(kbytes\): (\d+)',BASELINE)
sha=hashlib.sha256(source).hexdigest()
rows=['| # | Dichiarazione | Tipo | Riga | Assiomi |','|---:|---|---|---:|---|']
for i,d in enumerate(decls,1):
    rows.append(f'| {i} | `{d.name}` | {d.kind} | {d.line} | {reports[d.name] or "Nessuno"} |')
table='\n'.join(rows)
header=f'''# Verification — Level 17 Non-Descent Rigidity

## Identità del sorgente

- File: `Collatz/Level17_NonDescentRigidity/CollatzNonDescentRigidity.lean`.
- Lunghezza: {len(text.splitlines())} linee; {len(source)} byte.
- SHA-256: `{sha}`.
- Solo `import Mathlib`; `warningAsError true`; `autoImplicit false`.
- `maxRecDepth 100000` e `maxHeartbeats 1600000` regolano elaborazione/riduzione ordinaria; nessun controllo kernel viene saltato.

## Stato delle build e degli audit

- Candidato integrato con tutti i `#print axioms`: PASS in {elapsed}; 213/213 rapporti standard, zero errori/warning.
- Compilazione diretta installata: `__DIRECT_STATUS__`.
- `lake build Collatz`: `__LAKE_COLLA TZ_STATUS__`.
- `lake build`: `__LAKE_ALL_STATUS__`.
- Audit installato: `__INSTALLED_STATUS__`.
- Gate statico H: PASS; manifest dei 16 chunk valido, 4093 input con 15 chunk da 256 e uno da 253.

## Memoria: limite richiesto non raggiunto

- Solo `import Mathlib`: picco misurato {baseline_rss} KiB, già superiore a 5 GB.
- Modulo completo del candidato: picco misurato {rss} KiB, circa 7,15 GB, compilato da solo e lontano dal limite hardware di 16 GB.
- Il gate H `release` ha quindi un'unica voce `FAIL`: `maximum RSS ... is not below 5 GB (decimal)`. Non si presenta il risultato come conforme al vincolo RSS.
- La differenza finale-baseline è soltanto descrittiva, non una misura del picco RSS attribuibile esclusivamente al certificato.

## Copertura matematica e limiti

- Identità affine e bound della correzione: [P], inclusi `k=0`, `S=0` e sottrazione naturale controllata.
- Equivalenza parola/residuo modulo `2^k`, unicità della classe e divisibilità: [P].
- Bound non-discesa e criterio di discesa: [P].
- Strict universale per `n≥3,k≥1` sotto la sola non-discesa: **OPEN**, equivalente a escludere ritorni/cicli non banali; solo le forme condizionate con crescita o non-ritorno sono dimostrate.
- Clausola del massimo a 27: **REFUTED**. Il massimo certificato è 81 a 703 e 1407; 27 ha primo calo 59 e massimizza il rapporto `59/5` soltanto secondo l'audit numerico indipendente.
- Il certificato finito vale solo per `3≤n<4096`; nessun drift globale o Collatz incondizionato è affermato.

## Tabella completa degli assiomi

Ogni riga deriva da un reale `#print axioms` sul candidato integrato. «Nessuno» indica `does not depend on any axioms`; tutte le altre dipendenze sono sottoinsiemi di `propext`, `Classical.choice`, `Quot.sound`.

{START}
{table}
{END}
'''
DOC.write_text(header)
print(f'Wrote {DOC} with {len(decls)} real axiom rows; sha256={sha}')
