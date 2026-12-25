import Mathlib

/-!
# PDL finite-closure canonical completeness and forcing program instantiation: target signatures

This file is not the roadmap.  The roadmap is `README.md`.  It states suggested Lean 4
signatures for the definitions and headline targets of Nodes 1–4; discharging these
declarations does not exhaust the API specified in the roadmap.

The PDL syntax, Kripke semantics, finite Fischer–Ladner closure, background Lindenbaum
extension, finite-closure canonical completeness and forcing program instantiation are
self-contained over Mathlib.  The S4.2 modal logic of forcing, button–switch–ratchet
combinatorics and ergodic trajectory measures are outside this file and are specified by
`Roadmaps/TauCeti_Roadmap_Hamkins_Lowe_S42.md`.
-/

noncomputable section

universe u

namespace TauCetiRoadmap.PDLForcingModalLogic

/-! ## Node 1: PDL syntax, Kripke semantics, Segerberg calculus and soundness -/

inductive ForcingProg (AtomP : Type u) : Type u
  | atom : AtomP → ForcingProg AtomP
  | seq : ForcingProg AtomP → ForcingProg AtomP → ForcingProg AtomP
  | choice : ForcingProg AtomP → ForcingProg AtomP → ForcingProg AtomP
  | star : ForcingProg AtomP → ForcingProg AtomP
  deriving DecidableEq, Repr

infixl:60 " ;; " => ForcingProg.seq
infixl:55 " ⨆ " => ForcingProg.choice
postfix:max " star" => ForcingProg.star

inductive DynModalFormula (AtomF AtomP : Type u) : Type u
  | atom : AtomF → DynModalFormula AtomF AtomP
  | bot : DynModalFormula AtomF AtomP
  | imp : DynModalFormula AtomF AtomP → DynModalFormula AtomF AtomP →
      DynModalFormula AtomF AtomP
  | andDyn : DynModalFormula AtomF AtomP → DynModalFormula AtomF AtomP →
      DynModalFormula AtomF AtomP
  | iffDyn : DynModalFormula AtomF AtomP → DynModalFormula AtomF AtomP →
      DynModalFormula AtomF AtomP
  | boxProg : ForcingProg AtomP → DynModalFormula AtomF AtomP →
      DynModalFormula AtomF AtomP
  | boxAs : DynModalFormula AtomF AtomP → DynModalFormula AtomF AtomP
  deriving DecidableEq, Repr

infixr:25 " ⇒ " => DynModalFormula.imp

namespace DynModalFormula

variable {AtomF AtomP : Type u}

def top : DynModalFormula AtomF AtomP := bot ⇒ bot

def neg (φ : DynModalFormula AtomF AtomP) : DynModalFormula AtomF AtomP := φ ⇒ bot

def and (φ ψ : DynModalFormula AtomF AtomP) : DynModalFormula AtomF AtomP :=
  andDyn φ ψ

def or (φ ψ : DynModalFormula AtomF AtomP) : DynModalFormula AtomF AtomP :=
  neg φ ⇒ ψ

def iff (φ ψ : DynModalFormula AtomF AtomP) : DynModalFormula AtomF AtomP :=
  iffDyn φ ψ

end DynModalFormula

structure KripkeForcingModel (State AtomF AtomP : Type u) : Type (u + 1) where
  relAtom : AtomP → State → State → Prop
  satAtom : AtomF → State → Prop
  asTypical : State → Prop
  as_invariant_atom : ∀ {p : AtomP} {w v : State},
    asTypical w → relAtom p w v → asTypical v

def evalProg {State AtomP : Type u} (M : KripkeForcingModel State AtomF AtomP) :
    ForcingProg AtomP → State → State → Prop
  | .atom p => M.relAtom p
  | .seq α β => Relation.Comp (evalProg M α) (evalProg M β)
  | .choice α β => fun w v => evalProg M α w v ∨ evalProg M β w v
  | .star α => Relation.ReflTransGen (evalProg M α)

def Satisfies {State AtomF AtomP : Type u}
    (M : KripkeForcingModel State AtomF AtomP) (w : State) :
    DynModalFormula AtomF AtomP → Prop
  | .atom a => M.satAtom a w
  | .bot => False
  | .imp φ ψ => Satisfies M w φ → Satisfies M w ψ
  | .andDyn φ ψ => Satisfies M w φ ∧ Satisfies M w ψ
  | .iffDyn φ ψ => Satisfies M w φ ↔ Satisfies M w ψ
  | .boxProg α φ => ∀ v : State, evalProg M α w v → Satisfies M v φ
  | .boxAs φ => ∀ v : State, M.asTypical v → Satisfies M v φ

def ValidOn {State AtomF AtomP : Type u}
    (M : KripkeForcingModel State AtomF AtomP) (φ : DynModalFormula AtomF AtomP) : Prop :=
  ∀ w : State, Satisfies M w φ

inductive PropTautology {AtomF AtomP : Type u} :
    DynModalFormula AtomF AtomP → Prop
  | ax1 (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (φ ⇒ (ψ ⇒ φ))
  | ax2 (φ ψ χ : DynModalFormula AtomF AtomP) :
      PropTautology ((φ ⇒ (ψ ⇒ χ)) ⇒ ((φ ⇒ ψ) ⇒ (φ ⇒ χ)))
  | dne (φ : DynModalFormula AtomF AtomP) :
      PropTautology ((((φ ⇒ .bot) ⇒ .bot) ⇒ φ))
  | andIntro (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (φ ⇒ (ψ ⇒ DynModalFormula.andDyn φ ψ))
  | andLeft (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (DynModalFormula.andDyn φ ψ ⇒ φ)
  | andRight (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (DynModalFormula.andDyn φ ψ ⇒ ψ)
  | iffIntro (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology ((φ ⇒ ψ) ⇒ ((ψ ⇒ φ) ⇒ DynModalFormula.iffDyn φ ψ))
  | iffLeft (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (DynModalFormula.iffDyn φ ψ ⇒ (φ ⇒ ψ))
  | iffRight (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (DynModalFormula.iffDyn φ ψ ⇒ (ψ ⇒ φ))
  | orIntroLeft (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (φ ⇒ DynModalFormula.or φ ψ)
  | orIntroRight (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (ψ ⇒ DynModalFormula.or φ ψ)
  | orElim (φ ψ χ : DynModalFormula AtomF AtomP) :
      PropTautology ((φ ⇒ χ) ⇒ ((ψ ⇒ χ) ⇒ (DynModalFormula.or φ ψ ⇒ χ)))

inductive Derivable {AtomF AtomP : Type u} : DynModalFormula AtomF AtomP → Prop
  | propTaut {φ : DynModalFormula AtomF AtomP} :
      PropTautology φ → Derivable φ
  | mp {φ ψ : DynModalFormula AtomF AtomP} :
      Derivable (φ ⇒ ψ) → Derivable φ → Derivable ψ
  | boxK (α : ForcingProg AtomP) (φ ψ : DynModalFormula AtomF AtomP) :
      Derivable (DynModalFormula.boxProg α (φ ⇒ ψ) ⇒
        (DynModalFormula.boxProg α φ ⇒ DynModalFormula.boxProg α ψ))
  | necBox (α : ForcingProg AtomP) {φ : DynModalFormula AtomF AtomP} :
      Derivable φ → Derivable (DynModalFormula.boxProg α φ)
  | pdlComp (α β : ForcingProg AtomP) (φ : DynModalFormula AtomF AtomP) :
      Derivable (DynModalFormula.iff
        (DynModalFormula.boxProg (α ;; β) φ)
        (DynModalFormula.boxProg α (DynModalFormula.boxProg β φ)))
  | pdlChoice (α β : ForcingProg AtomP) (φ : DynModalFormula AtomF AtomP) :
      Derivable (DynModalFormula.iff
        (DynModalFormula.boxProg (α ⨆ β) φ)
        (DynModalFormula.and (DynModalFormula.boxProg α φ)
          (DynModalFormula.boxProg β φ)))
  | pdlUnfold (α : ForcingProg AtomP) (φ : DynModalFormula AtomF AtomP) :
      Derivable (DynModalFormula.iff
        (DynModalFormula.boxProg α.star φ)
        (DynModalFormula.and φ
          (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ))))
  | pdlInduction (α : ForcingProg AtomP) (φ : DynModalFormula AtomF AtomP) :
      Derivable (DynModalFormula.and φ
        (DynModalFormula.boxProg α.star (φ ⇒ DynModalFormula.boxProg α φ)) ⇒
        DynModalFormula.boxProg α.star φ)
  | necBoxAs {φ : DynModalFormula AtomF AtomP} :
      Derivable φ → Derivable (DynModalFormula.boxAs φ)
  | boxAsInvAtom (p : AtomP) (φ : DynModalFormula AtomF AtomP) :
      Derivable (DynModalFormula.boxAs φ ⇒
        DynModalFormula.boxAs (DynModalFormula.boxProg (.atom p) φ))

inductive Derives {AtomF AtomP : Type u}
    (Γ : Set (DynModalFormula AtomF AtomP)) : DynModalFormula AtomF AtomP → Prop
  | hyp {φ : DynModalFormula AtomF AtomP} : φ ∈ Γ → Derives Γ φ
  | axm {φ : DynModalFormula AtomF AtomP} : Derivable φ → Derives Γ φ
  | mp {φ ψ : DynModalFormula AtomF AtomP} :
      Derives Γ (φ ⇒ ψ) → Derives Γ φ → Derives Γ ψ

def SyntacticallyConsistent {AtomF AtomP : Type u}
    (Γ : Set (DynModalFormula AtomF AtomP)) : Prop :=
  ¬ Derives Γ .bot

theorem soundness {State AtomF AtomP : Type u}
    (M : KripkeForcingModel State AtomF AtomP)
    {φ : DynModalFormula AtomF AtomP} (h : Derivable φ) : ValidOn M φ := by
  sorry

theorem derives_sound {State AtomF AtomP : Type u}
    (M : KripkeForcingModel State AtomF AtomP)
    {Γ : Set (DynModalFormula AtomF AtomP)} {w : State}
    (hΓ : ∀ ψ, ψ ∈ Γ → Satisfies M w ψ)
    {φ : DynModalFormula AtomF AtomP} (h : Derives Γ φ) : Satisfies M w φ := by
  sorry

theorem derives_imp_of_derives_insert {AtomF AtomP : Type u}
    {Γ : Set (DynModalFormula AtomF AtomP)} {ψ φ : DynModalFormula AtomF AtomP} :
    Derives (insert ψ Γ) φ → Derives Γ (ψ ⇒ φ) := by
  sorry

/-! ## Node 2: finite Fischer–Ladner closure and background Lindenbaum extension -/

structure ClosureSet (AtomF AtomP : Type u) where
  carrier : Set (DynModalFormula AtomF AtomP)
  closed_imp : ∀ {φ ψ : DynModalFormula AtomF AtomP},
    (φ ⇒ ψ) ∈ carrier → φ ∈ carrier ∧ ψ ∈ carrier
  closed_boxProg : ∀ {α : ForcingProg AtomP} {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxProg α φ ∈ carrier → φ ∈ carrier
  closed_boxAs : ∀ {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxAs φ ∈ carrier → φ ∈ carrier

structure FiniteClosureSet (AtomF AtomP : Type u) where
  carrier : Finset (DynModalFormula AtomF AtomP)
  closed_imp : ∀ {φ ψ : DynModalFormula AtomF AtomP},
    (φ ⇒ ψ) ∈ carrier → φ ∈ carrier ∧ ψ ∈ carrier
  closed_andDyn : ∀ {φ ψ : DynModalFormula AtomF AtomP},
    DynModalFormula.andDyn φ ψ ∈ carrier → φ ∈ carrier ∧ ψ ∈ carrier
  closed_iffDyn : ∀ {φ ψ : DynModalFormula AtomF AtomP},
    DynModalFormula.iffDyn φ ψ ∈ carrier → φ ∈ carrier ∧ ψ ∈ carrier
  closed_boxProg : ∀ {α : ForcingProg AtomP} {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxProg α φ ∈ carrier → φ ∈ carrier
  closed_boxAs : ∀ {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxAs φ ∈ carrier → φ ∈ carrier
  closed_neg : ∀ {φ : DynModalFormula AtomF AtomP},
    φ ∈ carrier → (∃ ψ : DynModalFormula AtomF AtomP, φ = (ψ ⇒ .bot)) ∨
      (φ ⇒ .bot) ∈ carrier
  closed_seq : ∀ {α β : ForcingProg AtomP} {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxProg (α ;; β) φ ∈ carrier →
    DynModalFormula.boxProg α (DynModalFormula.boxProg β φ) ∈ carrier
  closed_choice : ∀ {α β : ForcingProg AtomP} {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxProg (α ⨆ β) φ ∈ carrier →
    DynModalFormula.andDyn (DynModalFormula.boxProg α φ)
      (DynModalFormula.boxProg β φ) ∈ carrier
  closed_star : ∀ {α : ForcingProg AtomP} {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxProg α.star φ ∈ carrier →
    DynModalFormula.andDyn φ
      (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ)) ∈ carrier

def FiniteClosureSet.toClosureSet {AtomF AtomP : Type u}
    (C : FiniteClosureSet AtomF AtomP) : ClosureSet AtomF AtomP where
  carrier := {φ | φ ∈ C.carrier}
  closed_imp := fun h => C.closed_imp h
  closed_boxProg := fun h => C.closed_boxProg h
  closed_boxAs := fun h => C.closed_boxAs h

noncomputable def flClosure {AtomF AtomP : Type u}
    (φ : DynModalFormula AtomF AtomP) : FiniteClosureSet AtomF AtomP := by
  sorry

theorem flClosure_mem_self {AtomF AtomP : Type u}
    (φ : DynModalFormula AtomF AtomP) : φ ∈ (flClosure φ).carrier := by
  sorry

structure MaximalConsistentIn {AtomF AtomP : Type u}
    (C : ClosureSet AtomF AtomP) (Γ : Set (DynModalFormula AtomF AtomP)) : Prop where
  subset_closure : Γ ⊆ C.carrier
  consistent : SyntacticallyConsistent Γ
  maximal : ∀ Δ : Set (DynModalFormula AtomF AtomP),
    Δ ⊆ C.carrier → SyntacticallyConsistent Δ → Γ ⊆ Δ → Δ ⊆ Γ

theorem finite_mcs_with_background {AtomF AtomP : Type u}
    (C : FiniteClosureSet AtomF AtomP) {T : Set (DynModalFormula AtomF AtomP)}
    (hT : SyntacticallyConsistent T) :
    ∃ D : Set (DynModalFormula AtomF AtomP),
      MaximalConsistentIn C.toClosureSet D ∧
      SyntacticallyConsistent (T ∪ D) ∧ T ∩ (C.carrier : Set _) ⊆ D := by
  sorry

noncomputable def mcsChar {AtomF AtomP : Type u}
    (C : FiniteClosureSet AtomF AtomP)
    (Δ : Set (DynModalFormula AtomF AtomP)) : DynModalFormula AtomF AtomP := by
  sorry

noncomputable def mcsEnum {AtomF AtomP : Type u}
    (C : FiniteClosureSet AtomF AtomP) :
    List {Γ : Set (DynModalFormula AtomF AtomP) //
      MaximalConsistentIn C.toClosureSet Γ} := by
  sorry

noncomputable def canonicalModel {AtomF AtomP : Type u}
    (C : ClosureSet AtomF AtomP)
    (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} → MaximalConsistentIn C Γ → Prop)
    (asTypInv : ∀ {p : AtomP}
      {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) // MaximalConsistentIn C Γ}},
      asTyp Γ₁.2 → (∀ φ, DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1) →
      asTyp Γ₂.2) :
    KripkeForcingModel {Γ : Set (DynModalFormula AtomF AtomP) // MaximalConsistentIn C Γ}
      AtomF AtomP where
  relAtom := fun p Γ₁ Γ₂ =>
    ∀ φ : DynModalFormula AtomF AtomP,
      DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1
  satAtom := fun a Γ => DynModalFormula.atom a ∈ Γ.1
  asTypical := fun Γ => asTyp Γ.2
  as_invariant_atom := by
    intro p Γ₁ Γ₂ hTyp hRel
    exact asTypInv hTyp hRel

/-! ## Node 3: finite canonical truth lemma and finite completeness -/

theorem canonical_boxProg_elim {AtomF AtomP : Type u}
    (C : FiniteClosureSet AtomF AtomP)
    (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} →
      MaximalConsistentIn C.toClosureSet Γ → Prop)
    (asTypInv : ∀ {p : AtomP}
      {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) //
        MaximalConsistentIn C.toClosureSet Γ}},
      asTyp Γ₁.2 →
      (∀ φ : DynModalFormula AtomF AtomP,
        DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1) →
      asTyp Γ₂.2)
    (α : ForcingProg AtomP) :
    ∀ {φ : DynModalFormula AtomF AtomP}
      {Γ Δ : {Γ : Set (DynModalFormula AtomF AtomP) //
        MaximalConsistentIn C.toClosureSet Γ}},
      DynModalFormula.boxProg α φ ∈ Γ.1 →
      evalProg (canonicalModel C.toClosureSet asTyp asTypInv) α Γ Δ → φ ∈ Δ.1 := by
  sorry

theorem canonical_boxProg_intro {AtomF AtomP : Type u}
    (C : FiniteClosureSet AtomF AtomP)
    (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} →
      MaximalConsistentIn C.toClosureSet Γ → Prop)
    (asTypInv : ∀ {p : AtomP}
      {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) //
        MaximalConsistentIn C.toClosureSet Γ}},
      asTyp Γ₁.2 →
        (∀ φ : DynModalFormula AtomF AtomP,
          DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1) →
        asTyp Γ₂.2)
    (α : ForcingProg AtomP) :
    ∀ {θ : DynModalFormula AtomF AtomP}
      {Γ : {Γ : Set (DynModalFormula AtomF AtomP) //
        MaximalConsistentIn C.toClosureSet Γ}},
      (∀ Δ : {Δ : Set (DynModalFormula AtomF AtomP) //
        MaximalConsistentIn C.toClosureSet Δ},
        evalProg (canonicalModel C.toClosureSet asTyp asTypInv) α Γ Δ →
        Derives Δ.1 θ) → Derives Γ.1 (DynModalFormula.boxProg α θ) := by
  sorry

theorem canonical_truth_lemma {AtomF AtomP : Type u}
    (C : FiniteClosureSet AtomF AtomP)
    (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} →
      MaximalConsistentIn C.toClosureSet Γ → Prop)
    (asTypInv : ∀ {p : AtomP}
      {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) //
        MaximalConsistentIn C.toClosureSet Γ}},
      asTyp Γ₁.2 →
        (∀ φ : DynModalFormula AtomF AtomP,
          DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1) →
        asTyp Γ₂.2)
    (hBoxAs : ∀ {Γ : {Γ : Set (DynModalFormula AtomF AtomP) //
      MaximalConsistentIn C.toClosureSet Γ}} {ψ : DynModalFormula AtomF AtomP},
      DynModalFormula.boxAs ψ ∈ C.carrier →
      (DynModalFormula.boxAs ψ ∈ Γ.1 ↔
        ∀ Δ : {Δ : Set (DynModalFormula AtomF AtomP) //
          MaximalConsistentIn C.toClosureSet Δ},
          asTyp Δ.2 → ψ ∈ Δ.1)) :
    ∀ (φ : DynModalFormula AtomF AtomP), φ ∈ C.carrier →
      ∀ Γ : {Γ : Set (DynModalFormula AtomF AtomP) //
        MaximalConsistentIn C.toClosureSet Γ},
        Satisfies (canonicalModel C.toClosureSet asTyp asTypInv) Γ φ ↔ φ ∈ Γ.1 := by
  sorry

theorem complete_of_finite_closure {AtomF AtomP : Type u}
    (C : FiniteClosureSet AtomF AtomP)
    (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} →
      MaximalConsistentIn C.toClosureSet Γ → Prop)
    (asTypInv : ∀ {p : AtomP}
      {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) //
        MaximalConsistentIn C.toClosureSet Γ}},
      asTyp Γ₁.2 →
        (∀ φ : DynModalFormula AtomF AtomP,
          DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1) →
        asTyp Γ₂.2)
    (hBoxAs : ∀ {Γ : {Γ : Set (DynModalFormula AtomF AtomP) //
      MaximalConsistentIn C.toClosureSet Γ}} {ψ : DynModalFormula AtomF AtomP},
      DynModalFormula.boxAs ψ ∈ C.carrier →
      (DynModalFormula.boxAs ψ ∈ Γ.1 ↔
        ∀ Δ : {Δ : Set (DynModalFormula AtomF AtomP) //
          MaximalConsistentIn C.toClosureSet Δ},
          asTyp Δ.2 → ψ ∈ Δ.1))
    {φ : DynModalFormula AtomF AtomP} (hφC : φ ∈ C.carrier)
    (hValid : ValidOn (canonicalModel C.toClosureSet asTyp asTypInv) φ) : Derivable φ := by
  sorry

theorem flClosure_complete {AtomF AtomP : Type u}
    (φ : DynModalFormula AtomF AtomP)
    (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} →
      MaximalConsistentIn (flClosure φ).toClosureSet Γ → Prop)
    (asTypInv : ∀ {p : AtomP}
      {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) //
        MaximalConsistentIn (flClosure φ).toClosureSet Γ}},
      asTyp Γ₁.2 →
        (∀ ψ : DynModalFormula AtomF AtomP,
          DynModalFormula.boxProg (.atom p) ψ ∈ Γ₁.1 → ψ ∈ Γ₂.1) →
        asTyp Γ₂.2)
    (hBoxAs : ∀ {Γ : {Γ : Set (DynModalFormula AtomF AtomP) //
      MaximalConsistentIn (flClosure φ).toClosureSet Γ}}
      {ψ : DynModalFormula AtomF AtomP},
      DynModalFormula.boxAs ψ ∈ (flClosure φ).carrier →
      (DynModalFormula.boxAs ψ ∈ Γ.1 ↔
        ∀ Δ : {Δ : Set (DynModalFormula AtomF AtomP) //
          MaximalConsistentIn (flClosure φ).toClosureSet Δ},
          asTyp Δ.2 → ψ ∈ Δ.1))
    (hValid : ValidOn
      (canonicalModel (flClosure φ).toClosureSet asTyp asTypInv) φ) :
    Derivable φ := by
  sorry

/-! ## Node 4: PDL forcing program instantiation -/

inductive ForcingAtom : Type u
  | cohen : ForcingAtom
  | collapse : ForcingAtom
  deriving DecidableEq, Repr

inductive CHModalAtom : Type u
  | ch : CHModalAtom
  | notCh : CHModalAtom
  deriving DecidableEq, Repr

abbrev CHProg := ForcingProg ForcingAtom.{u}
abbrev CHFormula := DynModalFormula CHModalAtom.{u} ForcingAtom.{u}

def progCohen : CHProg := ForcingProg.atom ForcingAtom.cohen
def progCollapse : CHProg := ForcingProg.atom ForcingAtom.collapse

def formCH : CHFormula := DynModalFormula.atom CHModalAtom.ch
def formNotCH : CHFormula := DynModalFormula.atom CHModalAtom.notCh

def diamondProg (α : CHProg) (φ : CHFormula) : CHFormula :=
  DynModalFormula.neg (DynModalFormula.boxProg α (DynModalFormula.neg φ))

theorem boxAs_diamond_cohenStar_notCH_of_reach
    {State : Type u} (M : KripkeForcingModel State CHModalAtom.{u} ForcingAtom.{u})
    (hReach : ∀ v : State, M.asTypical v →
      ∃ u : State, evalProg M progCohen.star v u ∧ Satisfies M u formNotCH) :
    ValidOn M (DynModalFormula.boxAs (diamondProg progCohen.star formNotCH)) := by
  sorry

theorem diamond_collapseStar_ch_of_reachable
    {State : Type u} (M : KripkeForcingModel State CHModalAtom.{u} ForcingAtom.{u})
    {w u : State} (huStar : evalProg M progCollapse.star w u)
    (huCH : Satisfies M u formCH) :
    Satisfies M w (diamondProg progCollapse.star formCH) := by
  sorry

theorem not_boxAs_ch_of_typical_counterexample
    {State : Type u} (M : KripkeForcingModel State CHModalAtom.{u} ForcingAtom.{u})
    {v₀ : State} (hv₀ : M.asTypical v₀) (hNotCH : ¬ Satisfies M v₀ formCH) (w : State) :
    ¬ Satisfies M w (DynModalFormula.boxAs formCH) := by
  sorry

theorem ch_fragility_reach_conj
    {State : Type u} (M : KripkeForcingModel State CHModalAtom.{u} ForcingAtom.{u})
    {w u v₀ : State} (hv₀ : M.asTypical v₀)
    (hReachCohen : ∀ v : State, M.asTypical v →
      ∃ z : State, evalProg M progCohen.star v z ∧ Satisfies M z formNotCH)
    (huCollapse : evalProg M progCollapse.star w u)
    (huCH : Satisfies M u formCH)
    (hNotCHv₀ : ¬ Satisfies M v₀ formCH) :
    Satisfies M w (DynModalFormula.boxAs (diamondProg progCohen.star formNotCH)) ∧
      Satisfies M w (diamondProg progCollapse.star formCH) ∧
      ¬ Satisfies M w (DynModalFormula.boxAs formCH) := by
  sorry

end TauCetiRoadmap.PDLForcingModalLogic
