# Lettura da modello del modulo limitato #22

Esito: **PASS — nessun gap nei risultati consegnati; l'obiettivo generale resta aperto**.

La copia pulita `22-proof.md` è stata letta contro le firme esportate e i componenti accettati. Ogni componente è stato inoltre ricompilato dal coordinatore.

- L'equazione unimodale conserva divisibilità, positività e strict gap; i controesempi per coda non pari ed `e = 0` sono effettivamente presenti.
- L'esclusione a 1 picco è per `r ≤ 64`; `onePeak_parameters_trivial_of_forall_gap` è soltanto una riduzione condizionata e non viene usata come prova per ogni `r`.
- La correzione multi-picco usa l'indice corretto: denominatori precedenti e potenze di 3 successive. `C > 0` implica `3^S < 2^K` e `n = C/(2^K-3^S)`.
- Il bound `n ≤ 26017` deriva dalla sharp correction; `n < 32768` è usato solo per i 128 chunk, non come scansione globale.
- La discesa è limitata a `n < 65536`, con ricerca lineare e prova di minimalità; il rapporto `59/5` e il massimo 135 sono verificati indipendentemente.
- Il caso `r > 64` non viene presentato come dimostrato e non viene nascosta la differenza fra audit numerico e teorema formale.
- Per il futuro Livello 14, `S` non viene confuso con `t`, e nessuna condizione Legendre o realizzazione di parità viene inventata.

Il modulo non afferma Collatz in modo incondizionato. L'obiettivo originale resta aperto soltanto per la generalizzazione a 1 picco oltre 64.
