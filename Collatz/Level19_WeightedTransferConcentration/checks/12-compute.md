# Ricalcolo del risultato finale #12

Sono stati rieseguiti dal coordinatore, tutti con esito PASS:

- m7 `audit_orbit.py`: 94,225 controlli su orbita e conteggi;
- m2 `audit_sparse_api.py`: preimmagini, 27,305 valori su basi, 1,270 azioni dense/sparse e 140 masse;
- m5 `audit_a.py`: distribuzioni binomiali fino a k=6, 2,730 fibre e 224 casi di massa;
- m4 `audit_rebel_count.py`: threshold, conteggi 1,1,1,4,5,6,22, Chernoff e rate 39/40;
- m6 `audit.py`: audit esatto per K=k≤6, inclusi rango uno, proiezioni e controesempi;
- m8 `audit_bridge.py`: identità affine, rigidità e tutti i controesempi;
- `verify_release.py`: 321 dichiarazioni/rapporti, 41 controlli, 8726 job e tutti i gate RSS.

Gli script esterni non sostituiscono il kernel: verificano la scelta delle definizioni e i certificati. La versione Lean generale del collasso non usa alcun `decide`; i piccoli `decide` rimanenti sono soltanto testimoni concreti del ponte.
