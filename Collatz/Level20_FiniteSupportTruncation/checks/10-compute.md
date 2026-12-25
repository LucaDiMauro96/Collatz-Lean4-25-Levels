# Ricalcolo del risultato finale #10

Sono stati rieseguiti dal coordinatore:

- m8 `dp_counts.py`: 78 coppie, 30 vuote e 8191 residui controllati due volte;
- audit diretto scritto dal coordinatore usando soltanto acceleratedStep: tutte le cardinalità e i totali coincidono;
- m2 `audit.py`: 91 support card, 78 intersezioni, 30 vuote, 13 decomposizioni, 90,114 controlli quasi, 1,776 catture e 8,178 proiezioni;
- m5 `audit_finite_support.py`: supporto, anelli, bounds e partizioni;
- m4 `audit_quasi.py`: 53,248 identità, 53,248 cap e 17,861 catture;
- m6 `audit_orbit_semantics.py`: iterate, positività, code e valori 1/2;
- m1 `audit_minimal.py`: semantica minimale e controesempi a interpretazioni troppo forti;
- m7 `audit_count_assembly.py`: zero, copertura e decomposizione;
- `verify_release.py`: 286 dichiarazioni/rapporti, 25 controlli, 78 intersezioni, 30 zeri, 8727 job e RSS.

I totali per k=0..12 sono `1,1,1,4,5,6,22,29,37,130,176,562,794`. Sono conseguenze esterne della decomposizione e non vengono presentati come wrapper Lean separati, per evitare un inutile picco di elaborazione.
