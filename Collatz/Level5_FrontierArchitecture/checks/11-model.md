# Revisione da altri modelli del claim #11

Tipo: `model` per i componenti non scritti dal coordinatore; il coordinatore ha personalmente ricompilato ogni file
accettato con `-DwarningAsError=true` e ha controllato i confini degli enunciati. Lo swarm `smxxf6tvu` usa otto
membri `moonshotai/kimi-k3.1-pro`.

- **m4/A:** dinamica esatta `Nat.size`, 11 report standard; verificati zero, overflow e confini.
- **m6/B:** quattro equivalenze di boundedness e cassetto `i+p ≤ 2^L`, 18 report standard.
- **m2/F:** pacchetto Level 6 e `level6_implies_level7`, 10 report standard; induzione e positività controllate.
- **m3/E:** `liminf`/`limsup`, successor, parità accelerata contro binary, 12 report standard.
- **m1/D:** stabilizzazione, equivalenze affini, `no_heightFreeRank` e finite-sup, 21 report standard.
- **m7/G:** audit indipendente e rebuild A–F, 25 report standard; conferma bound stretto e non-riduzione binaria.
- **m5/C:** raffinata, decomposizione, contromodelli e teoremi di necessità, 19 report standard; la conversa da
  convergenza a Lyapunov/cicli è stata letta per intero e ricompilata dopo l'aggiornamento.
- **m8/H:** audit di 23 URL primari, roadmap TauCeti, limiti d'accesso espliciti e nessuna costante inventata.

Il componente `CoherentStabilization` e l'integrazione `RefinedCarry` sono stati scritti dal coordinatore e
ricompilati separatamente. Non si attribuisce a quei wrapper una revisione indipendente; sono coperti dal kernel,
dalla lettura `self` e dall'audit incrociato m7. La roadmap aggiunge il nodo operativo 7 senza presentarlo come
risultato già dimostrato.
