# Note di lavoro — Level 25

## 1. Stato iniziale e confine

I Livelli 1–24 sono sigillati e non vanno modificati. Il Livello 25 deve essere autonomo, con la base semantica del Livello 24 rinominata nel namespace `CollatzGaussClosure` e le nuove dimostrazioni aggiunte senza duplicare API alternative non necessarie. Le frontiere asintotiche non vanno nascoste: il risultato finale resta condizionato finché non sono dimostrate in ZFC.

## 2. Coerenza dei prefissi

La formulazione esatta usa `n₀ = gaussCanonicalResidue w₀`, la lunghezza `k₀ = w₀.length` e l'orbita traslata `acceleratedOrbit n₀ k₀`. Il rapporto m3 propone induzione inversa sul suffisso: dalla stazionarietà finale si deduce prima quella del prefisso tramite congruenza e bound canonici, poi si identifica l'ultimo bit con `gaussCanonicalResidue_snoc_eq_self_iff`. La compilazione integrata e l'audit aritmetico sono in corso; nessun risultato è registrato come provato prima dell'esito del kernel.

## 3. Suffissi tutti veri

La traccia da verificare è: residuo finale in una fascia di size `L` ⇒ stazionarietà del prefisso ⇒ suffisso uguale alla parola di parità traslata ⇒ `2^m` divide l'orbita traslata più uno. Serve un bound additivo uniforme sull'orbita e sulla correzione che renda questa divisibilità impossibile quando `m ≥ 3*k₀+L+2`. Le sottrazioni naturali devono essere controllate tramite identità additive.

## 4. Parole periodiche

Per i blocchi ammessi, la formulazione letterale va distinta fra residui fissi per ogni prefisso, residui nella stessa fascia per ogni profondità sufficientemente grande e semplice periodicità della parola. Si richiedono prove uniformi oppure controesempi esatti; i certificati `k ≤ 12` non sostituiscono il risultato generale.

## 5. Equivalenza FSNT e maestro

La definizione del Livello 24 quantifica su tutte le parole ribelli e sul loro residuo nella fascia. La forma dinamica richiesta quantifica uniformemente sugli `n` nella stessa fascia e sui tempi successivi a `K₁`. La ricostruzione `gaussCanonicalResidue_parityWord` collega le due formulazioni per `k ≥ L`; per il ritorno dai soli `L ≥ 13` ai casi `2 ≤ L < 13` occorre una dimostrazione separata, non un'assunzione implicita. Il maestro deve riusare il ponte condizionato del Livello 24 senza affermare FSNT o NoCompWindow.

## 6. Risultati kernel accettati durante l'integrazione

La coerenza dei prefissi di m3 è compilata sul sorgente Level24 completo: 60,37 s, picco 10.971.656.192 byte, zero diagnostica; 8.001 coppie nell'audit e nessun mismatch. Il supporto aritmetico m7 è compilato insieme ad essa: 59,13 s, picco 11.092.852.736 byte. Il toolkit m1 e la fuga m2, dopo correzioni puntuali di linter/elaborazione nella copia di integrazione, compilano nel namespace `CollatzGaussClosure`: 62,15 s, picco 11.097.186.304 byte. La soglia uniforme dimostrata è `m ≥ k₀+L+1`, strettamente più forte di quella richiesta; il caso `m=k₀+L` è refutato da prefisso vuoto e parola tutta vera.

L'equivalenza FSNT m5 è compilata: 58,33 s, picco 11.057.950.720 byte. I casi bassi `2≤L<13` sono coperti dal certificato 4096 e dal cutoff uniforme 1660. Il maestro canonico `collatz_master_theorem_25` usa direttamente `FiniteSupportNonTrappingDynamic` e `NoCompensatedDropWindow`; `no_minimalCounterexample_25` ha le stesse premesse. Sono presenti anche gli alias pubblici richiesti. Questa API compila in 58,95 s con picco 11.218.386.944 byte. Nessuna delle due frontiere è dimostrata incondizionatamente.

## 7. Rigidità periodica: risultato aritmetico e stato Lean

L'audit indipendente conferma per ogni prefisso dei quattro blocchi la legge `2^k ∣ R(w)+d`, con `d=1,5,7,10`. Essa implica la fuga da ogni fascia fissata e formule esatte dopo le soglie. Le ripetizioni piene sono ribelli, ma non ogni prefisso proprio lo è. Il primo frammento m4 non è stato accettato: errore residuo nella legge `wordCorrection_append`, normalizzazione nonlineare di `(t+1)*u.length`, uso errato di `Nat.lt_size.mp`, e certificati `decide` bloccati dalla valutazione del residuo. m8 ha ricevuto la stessa richiesta di riparazione per i certificati concreti e per l'identità `2^L=2*2^(L-1)`. I frammenti difettosi non sono nel modulo corrente; saranno reintegrati soltanto dopo una build completa a zero errori/warning.
