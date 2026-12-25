# Level 25 — dimostrazione pulita

**Status:** `PROVED #11. The argument was checked by: lean, model.` La chiusura di Collatz è condizionata a `FiniteSupportNonTrappingDynamic` e `NoCompensatedDropWindow`, che restano OPEN. Le leggi uniformi e l’equivalenza FSNT sono dimostrate; non viene presentata una prova incondizionata della congettura.

Il gate è in `checks/siege-gate.log`; la revisione indipendente è in `checks/12-model.md`. Non sono stati usati risultati bibliografici esterni e nessuna revisione umana indipendente è stata effettuata.

## Enunciato

Il modulo autonomo `CollatzGaussClosure.lean`, nel namespace `CollatzGaussClosure`, dimostra in ZFC/Mathlib:

1. la coerenza `gaussCanonicalResidue_append_eq_self_iff` fra stazionarietà del residuo su un prefisso esteso e parola di parità dell'orbita traslata;
2. la fuga `uniform_suffix_all_true_escape` per ogni `L ≥ 2` e ogni `m ≥ 3*k₀+L+2`, ottenuta come corollario della soglia più forte `m ≥ k₀+L+1`;
3. per ogni prefisso di lunghezza `k` dei blocchi `TT`, `TTF`, `TFT`, `FTT`, la divisibilità `2^k ∣ R(w)+d`, con `d = 1,5,7,10`, e quindi `periodic_rebel_word_escape_p2_p3`;
4. `finiteSupportNonTrapping_iff_no_rebel_orbit`, l'equivalenza fra la frontiera FSNT e la sua forma dinamica elementare per `L ≥ 13`;
5. `collatz_master_theorem_25` e `no_minimalCounterexample_25`, entrambi con le premesse esplicite `FiniteSupportNonTrappingDynamic` e `NoCompensatedDropWindow`.

Le due frontiere restano OPEN. Non viene affermata una dimostrazione incondizionata di Collatz.

## 1. Coerenza dei prefissi

Sia `r = R(w₀)`. Per induzione inversa sul suffisso, nel passo `w ++ [b]` i bound canonici danno `r < 2^(w₀.length) ≤ 2^((w₀++w).length)`. Se il residuo finale è `r`, la congruenza `gaussCanonicalResidue_snoc_modEq` e l'unicità del rappresentante canonico implicano prima `R(w₀++w)=r`. L'ipotesi induttiva identifica il prefisso della parola di parità traslata. La legge `gaussCanonicalResidue_snoc_eq_self_iff` identifica poi l'ultimo bit; `parityVector_add`, ottenuto da `acceleratedOrbit_add`, sposta correttamente il tempo `k₀`. `List.append_singleton_inj` combina le due uguaglianze. Il viceversa ripercorre gli stessi passaggi senza circularità. Il caso vuoto è immediato e non richiede ipotesi di size.

## 2. Suffissi tutti veri

Non si inferisce `R(w₀)=R(w₀++w₁)`, che sarebbe falso già per `w₀=[]` e `w₁=TT`. Sia invece `N` il residuo canonico dell'intera parola. La ricostruzione `parityWord_gaussCanonicalResidue` e la decomposizione `parityWord_add` danno, dopo `k₀` passi, la parola `replicate m true`. Da ciò segue `2^m ∣ acceleratedOrbit N k₀ + 1` per congruenza affine e cancellazione coprima.

Per induzione diretta si dimostra il cap additivo

$$cycleCorrection(n,k)+2^k\le3^k.$$

Insieme a `cycleOdds n k ≤ k` e all'identità affine, esso dà

$$2^k(acceleratedOrbit(n,k)+1)\le3^k(n+1).$$

Se `N < 2^L`, la divisibilità implica quindi

$$2^{k₀+m}\le2^{k₀}(x+1)\le3^{k₀}(N+1)
\le2^{2k₀+L}.$$

Ma `m ≥ k₀+L+1` implica `k₀+m > 2k₀+L`, contraddizione. Quindi il residuo è almeno `2^L`; la soglia richiesta `m ≥ 3k₀+L+2` segue a fortiori. La soglia forte è ottimale: per prefisso vuoto e `m=L`, il residuo `2^L-1` appartiene alla fascia `L`.

## 3. Rigidità periodica

Per ogni blocco `u`, sia `B(t)=u^t`. La legge esatta di append

$$C(w++v)=3^{count(v,true)}C(w)+2^{|w|}C(v)$$

e l'identità finita `C(u)+d·2^{|u|}=9d` danno per induzione

$$C(B(t))+d\,2^{t|u|}=d\,9^t.$$

Per ogni prefisso proprio `v=u.take r` esiste un piccolo testimone naturale `e` con `3^{count(v,true)}d=C(v)+2^r e`. Sostituendo nella congruenza di Gauss si ottiene, senza sottrazioni,

$$2^{t|u|+r}\mid3^{2t+count(v,true)}(R(B(t)++v)+d),$$

e la coprimalità di una potenza di tre con una potenza di due cancella il primo fattore. Quindi `2^k ∣ R(w)+d` per ogni prefisso di lunghezza `k`.

Se `d ≤ 2^k`, la canonicità `R(w)<2^k` forza `R(w)+d=2^k`. Se `2^L+d ≤ 2^k`, ne segue `R(w) ≥ 2^L`, quindi nessuna appartenenza alla fascia `L`. Le ripetizioni piene sono ribelli poiché `2^{pt}=(2^p)^t ≤ 9^t=3^{2t}`; i prefissi parziali non sono necessariamente ribelli e i controesempi sono conservati. Le tabelle kernel fino a `k=12` usano formule uniformi oppure `eq_gaussCanonicalResidue_of_modEq` con quozienti aritmetici espliciti, mai una valutazione monolitica del residuo.

## 4. Equivalenza FSNT

La direzione FSNT ⇒ forma dinamica fissa lo stesso `K₁`: se `n` sta nella fascia e `k ≥ K₁`, una violazione della crescita renderebbe `parityWord n k` ribelle; `gaussCanonicalResidue_parityWord` ricostruisce `n` perché `Nat.size n ≤ k`, contro FSNT.

Per il ritorno, nei casi `L ≥ 13` si pone `n=R(ω)` e si usa `parityWord_gaussCanonicalResidue`: la crescita dinamica contraddice `IsRebelWord ω`.

Restano i casi `2 ≤ L < 13`. Qui `1 ≤ n ≤ 4096`; il certificato sigillato fornisce un tempo `k₀ ≤ 150` con orbita 1. Dopo quel tempo l'orbita alterna `1,2`, quindi `cycleOdds 1 s ≤ s/2+1`. Per `k ≥ 1660`, scrivendo `k=k₀+s`, si ha `q=s/2 ≥ 755` e `cycleOdds n k ≤ 151+q`. Infine, per `q=755+r`,

$$3^{151+q}=729^{151}3^r<1024^{151}4^r=2^{2q}\le2^k,$$

perché `729<1024` e `3^r≤4^r`. Quindi `K₁=1660` è uniforme per tutte le fasce basse. L'equivalenza è dimostrata, ma nessuno dei due predicati equivalenti è affermato incondizionatamente.

## 5. Maestro finale

`collatz_master_theorem_25` converte la premessa dinamica in FSNT tramite l'equivalenza e applica il ponte del Livello 24 con la seconda premessa `NoCompensatedDropWindow`. `no_minimalCounterexample_25` usa lo stesso argomento. Le nuove leggi uniformi non eliminano né nascondono queste due frontiere.

## 6. Verifica

Il sorgente ha 5.595 righe, 243.867 byte e SHA-256 `795b5fa47a84b5e5d2143ce3b5fe4dc451760417e28eeae1c48acdaa54951ad8`. Contiene 644 dichiarazioni, di cui 141 nuove dopo la base sigillata rinominata del Livello 24. Importa solo Mathlib, con `warningAsError true`; tutti i predicati `Prop` sono `abbrev`.

Le build diretta, `lake env lean` e `lake build Collatz` (8.732 job) passano senza errori/warning. Tutti i 644 rapporti reali `#print axioms` sono nell'ordine delle dichiarazioni e contengono soltanto sottoinsiemi di `propext`, `Classical.choice`, `Quot.sound`; dieci dichiarazioni non richiedono assiomi. I 196 controlli pubblici passano. Il picco massimo registrato è 11.230.347.264 byte, sotto 13 GB.
