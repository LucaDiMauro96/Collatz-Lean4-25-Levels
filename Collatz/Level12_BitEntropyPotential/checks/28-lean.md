# Riparazione strutturale — controllo Lean

PASS. Eliminato `bitPotentialDriftHypothesis_of_linearBitWindow` anche dalla base dell'assemblatore. `BitPotentialDriftHypothesis` è documentato come frontiera aperta. Aggiunto `zeroBits_orbit_block_le_iff_size_orbit_add_k_le`, conservando nome e tipo di `zeroBits_orbit_block_le` e chiarendo che si tratta della stessa disuguaglianza.

Verifiche reali dalla radice:

- `work/assemble_release.py` e build dell'assemblato — exit 0;
- modulo principale — exit 0, zero warning;
- `lake build` completo — 8731 job, exit 0 in 1:46.27;
- audit rigenerato — 187/187 rapporti pubblici e altrettanti nell'assemblato, solo `propext`, `Classical.choice`, `Quot.sound`;
- replay indipendente completo — 187/187 standard-only;
- `work/LinearToDrift.lean` ripulito dai due bridge vacui storici e ricompilato — exit 0.

Nessun `sorry`, `admit`, `native_decide`, assioma custom o `sorryAx`.
