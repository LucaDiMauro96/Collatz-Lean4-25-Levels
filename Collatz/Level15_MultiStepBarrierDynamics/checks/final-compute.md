# CHECK finale — ricalcolo indipendente

PASS sui dati finiti e sui controesempi; nessun CSV viene usato come sostituto del kernel.

1. **Range completo:** `work/independent_checks.py` e due implementazioni Python/C++ verificano tutti i 65.533 input `3≤n<65536`. Il fallimento `c=12` è esattamente `{31}`; `c=13` non ha fallimenti; il massimo rapporto è `62/5` a 31; il massimo primo tempo è 133 a 45127. A 31 non c'è calo fino a 61 e il primo è a 62, valore/potenziale `10/10`.
2. **Certificato installato:** `work/audit_installed_finite.py` ricostruisce tutti i 256 chunk e il dispatch ordinato, ricalcola ogni primo testimone e il bound `k≤13*size`, verifica 65.533 righe CSV e conferma 418 dichiarazioni pubbliche/418 print targets. Log `checks/release/chunk-structure.log`.
3. **Passi pari:** 32.768 coppie, con 16.383 casi di calo 1 e 16.384 di calo 2; la formula telescopica con parità è verificata su 131.054 casi e quella letterale fallisce in 32.767. A verifica aggiuntiva: 65.519 casi di divisibilità e classificazione successo/fallimento per quoziente pari/dispari.
4. **Non divisibilità:** il componente A ha 917.506 controlli generali e 245.760 merge al confine; la sola popCount del resto fallisce come previsto.
5. **Run dispari:** 32.768 run sotto 65536 hanno tutti differenza `+1`; tutti refutano `+2`. Size, popCount e potenziale concordano.
6. **Piccoli blocchi:** 15.360 controlli formula/segno e tutti i 48 testimoni. Ogni residuo ammette crescita, zero e calo; `m=116507` dà `ΔP=+1` per `(r,e)=(1,4)`; `m=0` dà cambio reale 0 contro formula `−4`.
7. **Barriere:** 905.216 controlli di identità, traslazione, creazione e controesempi, inclusi `n=9`, `n=4,p=0` e `n=1,p=1`.
8. **Interfaccia:** `27→31` dà `P:12→11`, size `5→5`, popCount `4→5`, bitPotential(1,1) `9→10`; 1.600/1.664 simulazioni standard concordano.
9. **Integrità:** assembler byte-idempotente; 63 artefatti di integrazione validi; manifest precedenti e tutti i 15 hash dei sorgenti sigillati validi.

Le cifre sopra sono audit esterni. I teoremi `finite_c13`, le refutazioni e le leggi generali restano subordinati ai replay Lean in `checks/final-lean.md`.
