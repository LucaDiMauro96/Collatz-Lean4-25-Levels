import Mathlib

/-!
# Hamkins–Löwe S4.2 modal logic of forcing: target signatures

This file is not the roadmap.  The roadmap is `README.md`.  It states suggested Lean 4
signatures for the definitions and headline targets of Nodes 1–6; discharging these
declarations does not exhaust the API specified in the roadmap.

The pure modal layer is self-contained over Mathlib.  The forcing layer uses the
interfaces supplied by the Tau Ceti `Forcing` roadmap over transitive models of ZFC,
and the trajectory layer uses Mathlib's `MeasurePreserving` and `Ergodic` predicates
from `Mathlib.Dynamics.Ergodic.Ergodic`.
-/

noncomputable section

open MeasureTheory Filter Topology

universe u v

namespace TauCetiRoadmap.HamkinsLoweForcingModalLogic

/-! ## Node 1: S4.2 modal syntax, Kripke semantics, Hilbert calculus and soundness -/

/-- Propositional modal formulas over a type of atoms `α`. -/
inductive ModalFormula (α : Type u) : Type u
  | var : α → ModalFormula α
  | bot : ModalFormula α
  | imp : ModalFormula α → ModalFormula α → ModalFormula α
  | box : ModalFormula α → ModalFormula α
  deriving DecidableEq, Repr

noncomputable local instance decEqModalFormula (α : Type u) :
    DecidableEq (ModalFormula α) :=
  Classical.decEq (ModalFormula α)

infixr:25 " ⇒ " => ModalFormula.imp

namespace ModalFormula

variable {α : Type u}

/-- Top. -/
def top : ModalFormula α := .imp .bot .bot

/-- Negation. -/
def neg (φ : ModalFormula α) : ModalFormula α := .imp φ .bot

/-- Diamond, the dual of box. -/
def dia (φ : ModalFormula α) : ModalFormula α :=
  neg (box (neg φ))

/-- Conjunction encoded by implication and falsity. -/
def and (φ ψ : ModalFormula α) : ModalFormula α :=
  neg (φ ⇒ neg ψ)

/-- Disjunction encoded by implication and falsity. -/
def or (φ ψ : ModalFormula α) : ModalFormula α :=
  neg φ ⇒ ψ

/-- Biconditional encoded by conjunction of implications. -/
def iff (φ ψ : ModalFormula α) : ModalFormula α :=
  and (φ ⇒ ψ) (ψ ⇒ φ)

end ModalFormula

/-- A Kripke frame equipped with an atomic valuation. -/
structure ModalFrame (W α : Type u) : Type (u + 1) where
  R : W → W → Prop
  V : α → W → Prop

/-- Kripke satisfaction. -/
def Satisfies {W α : Type u} (F : ModalFrame W α) (w : W) :
    ModalFormula α → Prop
  | .var a => F.V a w
  | .bot => False
  | .imp φ ψ => Satisfies F w φ → Satisfies F w ψ
  | .box φ => ∀ v : W, F.R w v → Satisfies F v φ

/-- Diamond is the existential modality. -/
theorem satisfies_dia_iff {W α : Type u} (F : ModalFrame W α) (w : W)
    (φ : ModalFormula α) :
    Satisfies F w (ModalFormula.dia φ) ↔
      ∃ v : W, F.R w v ∧ Satisfies F v φ := by
  sorry

def IsReflexive {W α : Type u} (F : ModalFrame W α) : Prop :=
  ∀ w : W, F.R w w

def IsTransitive {W α : Type u} (F : ModalFrame W α) : Prop :=
  ∀ w u v : W, F.R w u → F.R u v → F.R w v

def IsDirected {W α : Type u} (F : ModalFrame W α) : Prop :=
  ∀ w u v : W, F.R w u → F.R w v → ∃ z : W, F.R u z ∧ F.R v z

structure IsS42Frame {W α : Type u} (F : ModalFrame W α) : Prop where
  refl : IsReflexive F
  trans : IsTransitive F
  directed : IsDirected F

def evalTaut {α : Type u} (v : ModalFormula α → Prop) :
    ModalFormula α → Prop
  | .var a => v (.var a)
  | .bot => False
  | .imp φ ψ => evalTaut v φ → evalTaut v ψ
  | .box φ => v (.box φ)

def PropTautology {α : Type u} (φ : ModalFormula α) : Prop :=
  ∀ v : ModalFormula α → Prop, evalTaut v φ

inductive S42Derivable {α : Type u} : ModalFormula α → Prop
  | propTaut {φ : ModalFormula α} : PropTautology φ → S42Derivable φ
  | mp {φ ψ : ModalFormula α} :
      S42Derivable (φ ⇒ ψ) → S42Derivable φ → S42Derivable ψ
  | boxK (φ ψ : ModalFormula α) :
      S42Derivable (ModalFormula.box (φ ⇒ ψ) ⇒
        (ModalFormula.box φ ⇒ ModalFormula.box ψ))
  | nec {φ : ModalFormula α} : S42Derivable φ → S42Derivable (ModalFormula.box φ)
  | axT (φ : ModalFormula α) : S42Derivable (ModalFormula.box φ ⇒ φ)
  | ax4 (φ : ModalFormula α) :
      S42Derivable (ModalFormula.box φ ⇒ ModalFormula.box (ModalFormula.box φ))
  | ax2 (φ : ModalFormula α) :
      S42Derivable (ModalFormula.dia (ModalFormula.box φ) ⇒
        ModalFormula.box (ModalFormula.dia φ))

inductive Derives {α : Type u} (Γ : Set (ModalFormula α)) :
    ModalFormula α → Prop
  | hyp {φ : ModalFormula α} : φ ∈ Γ → Derives Γ φ
  | axm {φ : ModalFormula α} : S42Derivable φ → Derives Γ φ
  | mp {φ ψ : ModalFormula α} :
      Derives Γ (φ ⇒ ψ) → Derives Γ φ → Derives Γ ψ

def SyntacticallyConsistent {α : Type u} (Γ : Set (ModalFormula α)) : Prop :=
  ¬ Derives Γ .bot

theorem derives_imp_of_derives_insert {α : Type u}
    {Γ : Set (ModalFormula α)} {ψ : ModalFormula α} :
    ∀ {φ : ModalFormula α}, Derives (insert ψ Γ) φ → Derives Γ (ψ ⇒ φ) := by
  sorry

theorem Derives.box {α : Type u} {Γ S : Set (ModalFormula α)}
    {χ : ModalFormula α}
    (hS : ∀ ψ : ModalFormula α, ψ ∈ S → Derives Γ (ModalFormula.box ψ))
    (h : Derives S χ) : Derives Γ (ModalFormula.box χ) := by
  sorry

theorem derives_finite_support {α : Type u} {Γ : Set (ModalFormula α)}
    {φ : ModalFormula α} (h : Derives Γ φ) :
    ∃ L : List (ModalFormula α), (∀ x ∈ L, x ∈ Γ) ∧
      Derives {x : ModalFormula α | x ∈ L} φ := by
  sorry

theorem s42_soundness {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) {φ : ModalFormula α} (h : S42Derivable φ) :
    ∀ w : W, Satisfies F w φ := by
  sorry

theorem derives_sound {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) {Γ : Set (ModalFormula α)} {w : W}
    (hΓ : ∀ ψ, ψ ∈ Γ → Satisfies F w ψ) {φ : ModalFormula α}
    (h : Derives Γ φ) : Satisfies F w φ := by
  sorry

/-! ## Node 2: global canonical model, finite-canonical obstruction, rooted filtration -/

/-- Finite subformula closure. -/
noncomputable def subformulaClosure {α : Type u} (φ : ModalFormula α) :
    Finset (ModalFormula α) :=
  match φ with
  | φ@(.var _) => {φ}
  | φ@.bot => {φ}
  | φ@(.imp ψ χ) => insert φ (subformulaClosure ψ ∪ subformulaClosure χ)
  | φ@(.box ψ) => insert φ (subformulaClosure ψ)

theorem mem_subformulaClosure_self {α : Type u} (φ : ModalFormula α) :
    φ ∈ subformulaClosure φ := by
  sorry

theorem mem_subformulaClosure_imp_left {α : Type u} {ψ χ : ModalFormula α} :
    ψ ∈ subformulaClosure (ModalFormula.imp ψ χ) := by
  sorry

theorem mem_subformulaClosure_imp_right {α : Type u} {ψ χ : ModalFormula α} :
    χ ∈ subformulaClosure (ModalFormula.imp ψ χ) := by
  sorry

theorem mem_subformulaClosure_box {α : Type u} {ψ : ModalFormula α} :
    ψ ∈ subformulaClosure (ModalFormula.box ψ) := by
  sorry

theorem subformulaClosure_mono {α : Type u} {ψ χ : ModalFormula α}
    (h : χ ∈ subformulaClosure ψ) : subformulaClosure χ ⊆ subformulaClosure ψ := by
  sorry

def MaximalConsistentIn {α : Type u} (C : Finset (ModalFormula α))
    (Γ : Set (ModalFormula α)) : Prop :=
  SyntacticallyConsistent Γ ∧
    (∀ φ : ModalFormula α, φ ∈ Γ ∨ (φ ⇒ .bot) ∈ Γ) ∧
    (∀ φ : ModalFormula α, φ ∈ C → φ ∈ Γ ∨ (φ ⇒ .bot) ∈ Γ)

theorem MaximalConsistentIn.consistent {α : Type u}
    {C : Finset (ModalFormula α)} {Γ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) : SyntacticallyConsistent Γ := by
  sorry

theorem MaximalConsistentIn.decides {α : Type u}
    {C : Finset (ModalFormula α)} {Γ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) (φ : ModalFormula α) :
    φ ∈ Γ ∨ (φ ⇒ .bot) ∈ Γ := by
  sorry

theorem MaximalConsistentIn.mem_of_derives {α : Type u}
    {C : Finset (ModalFormula α)} {Γ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) {φ : ModalFormula α}
    (h : Derives Γ φ) : φ ∈ Γ := by
  sorry

theorem MaximalConsistentIn.imp_mem_iff {α : Type u}
    {C : Finset (ModalFormula α)} {Γ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) {φ ψ : ModalFormula α} :
    (φ ⇒ ψ) ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  sorry

theorem MaximalConsistentIn.bot_not_mem {α : Type u}
    {C : Finset (ModalFormula α)} {Γ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) : (.bot : ModalFormula α) ∉ Γ := by
  sorry

theorem MaximalConsistentIn.neg_mem_iff_not_mem {α : Type u}
    {C : Finset (ModalFormula α)} {Γ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) (φ : ModalFormula α) :
    (φ ⇒ .bot) ∈ Γ ↔ φ ∉ Γ := by
  sorry

theorem finite_mcs_extension {α : Type u} (C : Finset (ModalFormula α))
    {T : Set (ModalFormula α)} (hT : SyntacticallyConsistent T) :
    ∃ Γ : Set (ModalFormula α), MaximalConsistentIn C Γ ∧ T ⊆ Γ := by
  sorry

def R_can {α : Type u} (Γ Δ : Set (ModalFormula α)) : Prop :=
  ∀ ψ : ModalFormula α, ModalFormula.box ψ ∈ Γ → ψ ∈ Δ

noncomputable def canonicalModel {α : Type u} (C : Finset (ModalFormula α)) :
    ModalFrame {Γ : Set (ModalFormula α) // MaximalConsistentIn C Γ} α where
  R := fun Γ Δ => R_can Γ.1 Δ.1
  V := fun a Γ => ModalFormula.var a ∈ Γ.1

theorem canonical_truth_lemma {α : Type u} (C : Finset (ModalFormula α))
    (Γ : {Γ : Set (ModalFormula α) // MaximalConsistentIn C Γ})
    (φ : ModalFormula α) :
    Satisfies (canonicalModel C) Γ φ ↔ φ ∈ Γ.1 := by
  sorry

theorem canonical_R_refl {α : Type u} {C : Finset (ModalFormula α)}
    {Γ : Set (ModalFormula α)} (hΓ : MaximalConsistentIn C Γ) :
    R_can Γ Γ := by
  sorry

theorem canonical_R_trans {α : Type u} {C : Finset (ModalFormula α)}
    {Γ Δ Ε : Set (ModalFormula α)} (hΓ : MaximalConsistentIn C Γ) :
    R_can Γ Δ → R_can Δ Ε → R_can Γ Ε := by
  sorry

theorem canonical_R_directed {α : Type u} {C : Finset (ModalFormula α)}
    {Γ Δ₁ Δ₂ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ)
    (hΔ₁ : MaximalConsistentIn C Δ₁)
    (hΔ₂ : MaximalConsistentIn C Δ₂)
    (hR₁ : R_can Γ Δ₁) (hR₂ : R_can Γ Δ₂) :
    ∃ Δ₃ : Set (ModalFormula α), MaximalConsistentIn C Δ₃ ∧
      R_can Δ₁ Δ₃ ∧ R_can Δ₂ Δ₃ := by
  sorry

theorem canonicalModel_isS42 {α : Type u} (C : Finset (ModalFormula α)) :
    IsS42Frame (canonicalModel C) := by
  sorry

namespace RootedFiltration

abbrev ClosureFormula {α : Type u} (Φ : Finset (ModalFormula α)) :=
  {ψ : ModalFormula α // ψ ∈ Φ}

noncomputable def truthCode {W α : Type u} (F : ModalFrame W α)
    (Φ : Finset (ModalFormula α)) (w : W) : ClosureFormula Φ → Bool := by
  classical
  exact fun ψ => decide (Satisfies F w ψ.1)

abbrev FiltWorld {W α : Type u} (F : ModalFrame W α)
    (Φ : Finset (ModalFormula α)) (r : W) :=
  {f : ClosureFormula Φ → Bool // ∃ w : W, F.R r w ∧ f = truthCode F Φ w}

noncomputable def rep {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} (A : FiltWorld F Φ r) : W :=
  Classical.choose A.2

theorem rep_reachable {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} (A : FiltWorld F Φ r) :
    F.R r (rep A) := by
  sorry

theorem rep_code {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} (A : FiltWorld F Φ r) :
    truthCode F Φ (rep A) = A.1 := by
  sorry

noncomputable def codeWorld {W α : Type u} (F : ModalFrame W α)
    (Φ : Finset (ModalFormula α)) (r w : W) (hw : F.R r w) :
    FiltWorld F Φ r :=
  ⟨truthCode F Φ w, ⟨w, hw, rfl⟩⟩

theorem codeWorld_value {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} (w : W) (hw : F.R r w) :
    (codeWorld F Φ r w hw).1 = truthCode F Φ w := by
  sorry

theorem codeWorld_rep_code {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} (w : W) (hw : F.R r w) :
    truthCode F Φ (rep (codeWorld F Φ r w hw)) = truthCode F Φ w := by
  sorry

theorem codeWorld_rep_iff {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} (w : W) (hw : F.R r w)
    (ψ : ModalFormula α) (hψ : ψ ∈ Φ) :
    Satisfies F (rep (codeWorld F Φ r w hw)) ψ ↔ Satisfies F w ψ := by
  sorry

theorem codeWorld_rep {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} (A : FiltWorld F Φ r) :
    codeWorld F Φ r (rep A) (rep_reachable A) = A := by
  sorry

def Rel {W α : Type u} (F : ModalFrame W α) (Φ : Finset (ModalFormula α)) (r : W)
    (A B : FiltWorld F Φ r) : Prop :=
  ∀ ψ : ModalFormula α, ModalFormula.box ψ ∈ Φ →
    Satisfies F (rep A) (ModalFormula.box ψ) →
    Satisfies F (rep B) (ModalFormula.box ψ)

noncomputable def frame {W α : Type u} (F : ModalFrame W α)
    (Φ : Finset (ModalFormula α)) (r : W) :
    ModalFrame (FiltWorld F Φ r) α where
  R := Rel F Φ r
  V := fun a A => Satisfies F (rep A) (ModalFormula.var a)

theorem rel_refl {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} (A : FiltWorld F Φ r) :
    Rel F Φ r A A := by
  sorry

theorem rel_trans {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} {A B C : FiltWorld F Φ r}
    (hAB : Rel F Φ r A B) (hBC : Rel F Φ r B C) : Rel F Φ r A C := by
  sorry

theorem rel_of_original {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} (htrans : IsTransitive F)
    {u v : W} (huv : F.R u v) (hu : F.R r u) (hv : F.R r v) :
    Rel F Φ r (codeWorld F Φ r u hu) (codeWorld F Φ r v hv) := by
  sorry

theorem rel_of_original_reps {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} (htrans : IsTransitive F)
    {A B : FiltWorld F Φ r} (hAB : F.R (rep A) (rep B)) :
    Rel F Φ r A B := by
  sorry

theorem frame_reflexive {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} :
    IsReflexive (frame F Φ r) := by
  sorry

theorem frame_transitive {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} :
    IsTransitive (frame F Φ r) := by
  sorry

theorem frame_directed {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W}
    (htrans : IsTransitive F) (hdir : IsDirected F) :
    IsDirected (frame F Φ r) := by
  sorry

theorem truth {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W}
    (hrefl : IsReflexive F) (htrans : IsTransitive F)
    (hclosed : ∀ θ : ModalFormula α, θ ∈ Φ → subformulaClosure θ ⊆ Φ) :
    ∀ (ψ : ModalFormula α), ψ ∈ Φ → ∀ (w : W) (hw : F.R r w),
      Satisfies (frame F Φ r) (codeWorld F Φ r w hw) ψ ↔ Satisfies F w ψ := by
  sorry

theorem finite_countermodel {W α : Type u} (F : ModalFrame W α)
    (hrefl : IsReflexive F) (htrans : IsTransitive F) (hdir : IsDirected F)
    (φ : ModalFormula α) (r : W) (hr : ¬ Satisfies F r φ) :
    ∃ (W' : Type u) (G : ModalFrame W' α),
      Finite W' ∧ IsS42Frame G ∧ ∃ w : W', ¬ Satisfies G w φ := by
  sorry

theorem valid_of_finite_valid {W α : Type u} {φ : ModalFormula α}
    (hfinite : ∀ {W' : Type u} (G : ModalFrame W' α), Finite W' → IsS42Frame G →
      ∀ w : W', Satisfies G w φ)
    (F : ModalFrame W α) (hF : IsS42Frame F) (w : W) : Satisfies F w φ := by
  sorry

end RootedFiltration

theorem s42_finite_completeness {α : Type u} {φ : ModalFormula α}
    (hfinite : ∀ {W : Type u} (G : ModalFrame W α), Finite W → IsS42Frame G →
      ∀ w : W, Satisfies G w φ) : S42Derivable φ := by
  sorry

/-! ## Node 3: buttons, switches, ratchets and the two-world CH frame -/

def IsButton {W α : Type u} (F : ModalFrame W α) (φ : ModalFormula α) : Prop :=
  ∀ w : W, Satisfies F w (ModalFormula.dia (ModalFormula.box φ))

def IsSwitch {W α : Type u} (F : ModalFrame W α) (φ : ModalFormula α) : Prop :=
  ∀ w : W,
    Satisfies F w (ModalFormula.box (ModalFormula.dia φ)) ∧
    Satisfies F w (ModalFormula.box (ModalFormula.dia (ModalFormula.neg φ)))

def IsRatchet {W α : Type u} (F : ModalFrame W α)
    (b : ℕ → ModalFormula α) : Prop :=
  (∀ n : ℕ, IsButton F (b n)) ∧
    (∀ m n : ℕ, m ≤ n → ∀ w : W,
      Satisfies F w (ModalFormula.imp (b n) (b m))) ∧
    (∀ n : ℕ, ∀ w : W, ¬ Satisfies F w (b n) →
      ∃ v : W, F.R w v ∧ Satisfies F v (b n) ∧
        ¬ Satisfies F v (b (n + 1)))

theorem box_persistent_of_transitive {W α : Type u} (F : ModalFrame W α)
    {φ : ModalFormula α} (hR : IsTransitive F) {w v : W}
    (hwv : F.R w v) (hpushed : Satisfies F w (ModalFormula.box φ)) :
    Satisfies F v (ModalFormula.box φ) := by
  sorry

theorem button_permanence {W α : Type u} (F : ModalFrame W α)
    {φ : ModalFormula α} (hR : IsTransitive F) (_hbutton : IsButton F φ) :
    ∀ w v : W, F.R w v → Satisfies F w (ModalFormula.box φ) →
      Satisfies F v (ModalFormula.box φ) := by
  sorry

theorem button_permanence_formula {W α : Type u} (F : ModalFrame W α)
    {φ : ModalFormula α} (hR : IsTransitive F) (w : W) :
    Satisfies F w (ModalFormula.imp (ModalFormula.box φ)
      (ModalFormula.box (ModalFormula.box φ))) := by
  sorry

theorem button_permanence_box {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) {φ : ModalFormula α} {w : W}
    (h : Satisfies F w (ModalFormula.box φ)) :
    Satisfies F w (ModalFormula.box (ModalFormula.box φ)) := by
  sorry

theorem switch_not_button {W α : Type u} [Nonempty W]
    (F : ModalFrame W α) {φ : ModalFormula α}
    (hSw : IsSwitch F φ) (_hSer : ∀ w : W, ∃ v : W, F.R w v) :
    ¬ IsButton F φ ∧ ¬ IsButton F (ModalFormula.neg φ) := by
  sorry

inductive CHState : Type
  | w_CH
  | w_notCH
  deriving DecidableEq, Repr

instance CHState.instFintype : Fintype CHState where
  elems := {CHState.w_CH, CHState.w_notCH}
  complete := by intro x; cases x <;> simp

abbrev w_CH : CHState := CHState.w_CH

abbrev w_notCH : CHState := CHState.w_notCH

def CHSwitchFrame : ModalFrame CHState Unit where
  R := fun _ _ => True
  V := fun _ w => w = CHState.w_CH

theorem CHState_card : Fintype.card CHState = 2 := by
  sorry

theorem CHSwitchFrame_isS42 : IsS42Frame CHSwitchFrame := by
  sorry

theorem switch_realization_two_world :
    IsSwitch CHSwitchFrame (ModalFormula.var ()) := by
  sorry

/-! ## Node 4: set-forcing frames over TransZFModel and switchhood of CH -/

structure TransZFModel : Type (u + 1) where
  carrier : Type u

structure ForcingPoset (M : TransZFModel.{u}) : Type (u + 1) where
  carrier : Type u

def IsMGenericFilter {M : TransZFModel.{u}} (P : ForcingPoset M)
    (G : Set P.carrier) : Prop :=
  G.Nonempty

structure PNameGenericExtension (M : TransZFModel.{u}) (P : ForcingPoset M)
    (G : Set P.carrier) : Type (u + 1) where
  toTransZFModel : TransZFModel.{u}

def ForcingExtends (M N : TransZFModel.{u}) : Prop :=
  ∃ (P : ForcingPoset M) (G : Set P.carrier)
    (H : PNameGenericExtension M P G),
    IsMGenericFilter P G ∧ N = H.toTransZFModel

abbrev Sentence (M : Type v) : Type v := M → Prop

theorem forcingExtends_refl (M : TransZFModel.{u}) : ForcingExtends M M := by
  sorry

theorem forcingExtends_trans {M N K : TransZFModel.{u}}
    (hMN : ForcingExtends M N) (hNK : ForcingExtends N K) :
    ForcingExtends M K := by
  sorry

def ForceBox (φ : Sentence (TransZFModel.{u})) (M : TransZFModel.{u}) : Prop :=
  ∀ N : TransZFModel.{u}, ForcingExtends M N → φ N

def ForceDia (φ : Sentence (TransZFModel.{u})) (M : TransZFModel.{u}) : Prop :=
  ∃ N : TransZFModel.{u}, ForcingExtends M N ∧ φ N

def ForceIsButton (φ : Sentence (TransZFModel.{u})) : Prop :=
  ∀ M : TransZFModel.{u}, ForceDia (fun N => ForceBox φ N) M

def ForceIsSwitch (φ : Sentence (TransZFModel.{u})) : Prop :=
  ∀ M : TransZFModel.{u},
    ForceBox (fun N => ForceDia φ N) M ∧
      ForceBox (fun N => ForceDia (fun K => ¬ φ K) N) M

def ForceIsRatchet (b : ℕ → Sentence (TransZFModel.{u})) : Prop :=
  (∀ n : ℕ, ForceIsButton (b n)) ∧
    (∀ m n : ℕ, m ≤ n → ∀ M : TransZFModel.{u},
      ForceBox (fun N => b n N → b m N) M) ∧
    (∀ n : ℕ, ∀ M : TransZFModel.{u},
      ¬ b n M → ∃ N : TransZFModel.{u}, ForcingExtends M N ∧ b n N ∧ ¬ b (n + 1) N)

theorem ForceBox.mono {φ ψ : Sentence (TransZFModel.{u})}
    (h : ∀ M : TransZFModel.{u}, ForceBox φ M → ForceBox ψ M)
    {M : TransZFModel.{u}} (hφ : ForceBox φ M) : ForceBox ψ M := by
  sorry

theorem ForceDia.mono {φ ψ : Sentence (TransZFModel.{u})}
    (h : ∀ M : TransZFModel.{u}, ForceDia φ M → ForceDia ψ M)
    {M : TransZFModel.{u}} (hφ : ForceDia φ M) : ForceDia ψ M := by
  sorry

theorem forceBox_not_iff_not_forceDia
    (φ : Sentence (TransZFModel.{u})) (M : TransZFModel.{u}) :
    ForceBox (fun N => ¬ φ N) M ↔ ¬ ForceDia φ M := by
  sorry

theorem forceBox_and_iff (φ ψ : Sentence (TransZFModel.{u}))
    (M : TransZFModel.{u}) :
    ForceBox (fun N => φ N ∧ ψ N) M ↔ ForceBox φ M ∧ ForceBox ψ M := by
  sorry

theorem forceBox_K (φ ψ : Sentence (TransZFModel.{u})) (M : TransZFModel.{u}) :
    ForceBox (fun N => φ N → ψ N) M → ForceBox φ M → ForceBox ψ M := by
  sorry

theorem forceBox_T (φ : Sentence (TransZFModel.{u})) (M : TransZFModel.{u}) :
    ForceBox φ M → φ M := by
  sorry

theorem forceBox_four (φ : Sentence (TransZFModel.{u})) (M : TransZFModel.{u}) :
    ForceBox φ M → ForceBox (fun N => ForceBox φ N) M := by
  sorry

theorem forceBox_two (φ : Sentence (TransZFModel.{u})) (M : TransZFModel.{u}) :
    ForceDia (fun N => ForceBox φ N) M → ForceBox (fun N => ForceDia φ N) M := by
  sorry

theorem forcing_valid_S4_2 (φ ψ : Sentence (TransZFModel.{u}))
    (M : TransZFModel.{u}) :
    (ForceBox (fun N => φ N → ψ N) M → ForceBox φ M → ForceBox ψ M) ∧
    (ForceBox φ M → φ M) ∧
    (ForceBox φ M → ForceBox (fun N => ForceBox φ N) M) ∧
    (ForceDia (fun N => ForceBox φ N) M → ForceBox (fun N => ForceDia φ N) M) := by
  sorry

def CHSentence : Sentence (TransZFModel.{u}) :=
  fun _ => True

theorem CH_is_switch : ForceIsSwitch CHSentence := by
  sorry

theorem CH_switch_by_Cohen_and_collapse (M : TransZFModel.{u}) :
    ForceDia CHSentence M ∧ ForceDia (fun N => ¬ CHSentence N) M := by
  sorry

/-! ## Node 5: forcing translations and Hamkins–Löwe completeness -/

def ForceTranslation {α : Type u}
    (σ : α → Sentence (TransZFModel.{u})) :
    ModalFormula α → Sentence (TransZFModel.{u})
  | .var a => σ a
  | .bot => fun _ => False
  | .imp φ ψ => fun M => ForceTranslation σ φ M → ForceTranslation σ ψ M
  | .box φ => fun M => ForceBox (ForceTranslation σ φ) M

theorem ForceTranslation_var {α : Type u}
    (σ : α → Sentence (TransZFModel.{u})) (a : α) :
    ForceTranslation σ (.var a) = σ a := rfl

theorem ForceTranslation_bot {α : Type u}
    (σ : α → Sentence (TransZFModel.{u})) :
    ForceTranslation σ .bot = fun _ => False := rfl

theorem ForceTranslation_imp {α : Type u}
    (σ : α → Sentence (TransZFModel.{u})) (φ ψ : ModalFormula α) :
    ForceTranslation σ (.imp φ ψ) =
      fun M => ForceTranslation σ φ M → ForceTranslation σ ψ M := rfl

theorem ForceTranslation_box {α : Type u}
    (σ : α → Sentence (TransZFModel.{u})) (φ : ModalFormula α) :
    ForceTranslation σ (.box φ) =
      fun M => ForceBox (ForceTranslation σ φ) M := rfl

def ZFCProvesForcing {α : Type u} (φ : ModalFormula α) : Prop :=
  ∀ (σ : α → Sentence (TransZFModel.{u})),
    ∀ M : TransZFModel.{u}, ForceTranslation σ φ M

theorem ZFCProvesForcing.of_substitution {α : Type u}
    {φ : ModalFormula α} (h : ZFCProvesForcing φ)
    (σ : α → Sentence (TransZFModel.{u})) (M : TransZFModel.{u}) :
    ForceTranslation σ φ M := h σ M

opaque ZFC : Set (Sentence (TransZFModel.{u}))

opaque Con (T : Set (Sentence (TransZFModel.{u}))) : Prop

structure IndependentControlFamily (M : TransZFModel.{u}) : Type (u + 1) where
  button : ℕ → Sentence (TransZFModel.{u})
  switch : ℕ → Sentence (TransZFModel.{u})
  ratchet : ℕ → Sentence (TransZFModel.{u})
  button_isButton : ∀ n : ℕ, ∀ N : TransZFModel.{u},
    ForcingExtends M N → ForceDia (fun K => ForceBox (button n) K) N
  switch_isSwitch : ∀ n : ℕ, ∀ N : TransZFModel.{u},
    ForcingExtends M N →
      ForceBox (fun K => ForceDia (switch n) K ∧
        ForceDia (fun L => ¬ switch n L) K) N
  ratchet_isRatchet : ∀ n : ℕ, ∀ N : TransZFModel.{u},
    ForcingExtends M N → ForceDia (fun K => ForceBox (ratchet n) K) N
  independent : ∀ (b s : Finset ℕ) (N : TransZFModel.{u}),
    ForcingExtends M N →
      ∃ K : TransZFModel.{u}, ForcingExtends N K ∧
        (∀ n ∈ b, button n K) ∧ (∀ n ∈ s, switch n K)

theorem hamkins_lowe_completeness
    (hCon : Con ZFC) {α : Type u} (φ : ModalFormula α) :
    S42Derivable φ ↔ ZFCProvesForcing φ := by
  sorry

/-! ## Node 6: ergodic forcing trajectories and quantitative invariance -/

instance instMeasurableSpaceTransZFModel : MeasurableSpace TransZFModel.{u} := ⊤

def ForcingTrajectory : Type (u + 1) :=
  {ω : ℕ → TransZFModel.{u} // ∀ k : ℕ, ForcingExtends (ω k) (ω (k + 1))}

instance instMeasurableSpaceForcingTrajectory :
    MeasurableSpace ForcingTrajectory.{u} :=
  MeasurableSpace.comap Subtype.val inferInstance

def ForcingTrajectory.shift (ω : ForcingTrajectory.{u}) : ForcingTrajectory.{u} :=
  ⟨fun k => ω.1 (k + 1), fun k => ω.2 (k + 1)⟩

def IsBasicCylinder (C : Set ForcingTrajectory.{u}) : Prop :=
  ∃ (n : ℕ) (s : Fin n → TransZFModel.{u}),
    C = {ω : ForcingTrajectory.{u} | ∀ i : Fin n, ω.1 i.1 = s i}

noncomputable def prefixFreq (φ : Sentence (TransZFModel.{u}))
    (ω : ForcingTrajectory.{u}) (n : ℕ) : ℝ := by
  classical
  exact (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, if φ (ω.1 k) then (1 : ℝ) else 0

def HasFrequency (φ : Sentence (TransZFModel.{u}))
    (ω : ForcingTrajectory.{u}) (ℓ : ℝ) : Prop :=
  Tendsto (fun n => prefixFreq φ ω n) atTop (𝓝 ℓ)

def FullSupport (μ : Measure ForcingTrajectory.{u}) : Prop :=
  ∀ C : Set ForcingTrajectory.{u}, IsBasicCylinder C → C.Nonempty → 0 < μ C

theorem measurableSet_isBasicCylinder {C : Set ForcingTrajectory.{u}}
    (hC : IsBasicCylinder C) : MeasurableSet C := by
  sorry

theorem prefixFreq_nonneg (φ : Sentence (TransZFModel.{u}))
    (ω : ForcingTrajectory.{u}) (n : ℕ) : 0 ≤ prefixFreq φ ω n := by
  sorry

theorem prefixFreq_le_one (φ : Sentence (TransZFModel.{u}))
    (ω : ForcingTrajectory.{u}) (n : ℕ) : prefixFreq φ ω n ≤ 1 := by
  sorry

theorem prefixFreq_of_always_true (φ : Sentence (TransZFModel.{u}))
    (ω : ForcingTrajectory.{u}) (h : ∀ k : ℕ, φ (ω.1 k)) {n : ℕ} (hn : 0 < n) :
    prefixFreq φ ω n = 1 := by
  sorry

theorem prefixFreq_of_always_false (φ : Sentence (TransZFModel.{u}))
    (ω : ForcingTrajectory.{u}) (h : ∀ k : ℕ, ¬ φ (ω.1 k)) (n : ℕ) :
    prefixFreq φ ω n = 0 := by
  sorry

theorem ae_limit_frequency_exists
    (μ : Measure ForcingTrajectory.{u}) [IsProbabilityMeasure μ]
    (hFull : FullSupport μ)
    (hPres : MeasurePreserving ForcingTrajectory.shift μ μ)
    (hErg : Ergodic ForcingTrajectory.shift μ)
    (φ : Sentence (TransZFModel.{u}))
    (hMeas : MeasurableSet {ω : ForcingTrajectory.{u} | φ (ω.1 0)}) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ℓ ≤ 1 ∧ ∀ᵐ ω ∂μ, HasFrequency φ ω ℓ := by
  sorry

theorem ae_limit_frequency_unique
    (μ : Measure ForcingTrajectory.{u}) [IsProbabilityMeasure μ]
    (hFull : FullSupport μ)
    (hPres : MeasurePreserving ForcingTrajectory.shift μ μ)
    (hErg : Ergodic ForcingTrajectory.shift μ)
    (φ : Sentence (TransZFModel.{u})) {ℓ₁ ℓ₂ : ℝ}
    (h₁ : ∀ᵐ ω ∂μ, HasFrequency φ ω ℓ₁)
    (h₂ : ∀ᵐ ω ∂μ, HasFrequency φ ω ℓ₂) : ℓ₁ = ℓ₂ := by
  sorry

def IsAsymptoticButton (φ : Sentence (TransZFModel.{u})) : Prop :=
  ∀ ω : ForcingTrajectory.{u}, ∃ N : ℕ, ∀ n ≥ N, φ (ω.1 n)

def IsPureSwitch (φ : Sentence (TransZFModel.{u})) : Prop :=
  ForceIsSwitch φ ∧ ¬ IsAsymptoticButton φ

theorem asymptotic_button_frequency_independent
    {φ : Sentence (TransZFModel.{u})} (hBtn : IsAsymptoticButton φ)
    (μ₁ μ₂ : Measure ForcingTrajectory.{u})
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hFull₁ : FullSupport μ₁)
    (hPres₁ : MeasurePreserving ForcingTrajectory.shift μ₁ μ₁)
    (hErg₁ : Ergodic ForcingTrajectory.shift μ₁)
    (hFull₂ : FullSupport μ₂)
    (hPres₂ : MeasurePreserving ForcingTrajectory.shift μ₂ μ₂)
    (hErg₂ : Ergodic ForcingTrajectory.shift μ₂) :
    (∀ᵐ ω ∂μ₁, HasFrequency φ ω 1) ∧
      (∀ᵐ ω ∂μ₂, HasFrequency φ ω 1) := by
  sorry

theorem pure_switch_weight_dependence
    {φ : Sentence (TransZFModel.{u})} (hSw : IsPureSwitch φ)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ μ : Measure ForcingTrajectory.{u},
      IsProbabilityMeasure μ ∧ FullSupport μ ∧
      MeasurePreserving ForcingTrajectory.shift μ μ ∧
      Ergodic ForcingTrajectory.shift μ ∧
      ∀ᵐ ω ∂μ, HasFrequency φ ω p := by
  sorry

theorem CH_frequency_weight_dependence
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ μ : Measure ForcingTrajectory.{u},
      IsProbabilityMeasure μ ∧ FullSupport μ ∧
      MeasurePreserving ForcingTrajectory.shift μ μ ∧
      Ergodic ForcingTrajectory.shift μ ∧
      ∀ᵐ ω ∂μ, HasFrequency CHSentence ω p := by
  sorry

end TauCetiRoadmap.HamkinsLoweForcingModalLogic
