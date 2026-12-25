# Audit indipendente dello swarm sul risultato finale #12

Lo swarm `smy1bzuor` ha usato `moonshotai/kimi-k3.1-pro`. Sono state accettate sei soluzioni dopo riesecuzione/build: m7 (orbita), m2 (API sparsa), m4 (Chernoff), m5 (binomiale), m8 (ponte), m6 (audit e proiezione). La direzione C di m3 ha fornito il collasso generale; il suo sorgente originale è stato respinto per errori elaborativi, quindi il coordinatore ha applicato le riparazioni elencate nel verdetto e ha verificato il risultato nella build completa. Non viene contata come soluzione accettata senza verifica.

L'audit F conferma: binomiale e massa, bound 39/40, fattori rango uno, proiezione idempotente e annullamento sul kernel pesato. In particolare, la proiezione fissa il vettore costante e non ammette contrazione globale in alcuna norma; il sottospazio corretto è il kernel del pairing pesato, non il generico somma-zero.

Il ponte D è stato mantenuto entro il suo scope: equivalenza affine e residui, con testimoni che refutano correction_lt⇒rebel, bound non stretto⇒discesa e small-C⇒discesa. Nessun modello ha rivendicato una dimostrazione globale di Collatz o una misura dei sopravvissuti da usare come prova di esclusione dei cicli.
