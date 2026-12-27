import CombUnipotent.Theory.TypeAPacketMatch

/-! # The literal isomorphism classes of smooth representations -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace Paper
open TypeAPacket UnitaryLift

variable {G : Type} [Group G] {U : Type} {P : Action G → Prop} {π : U → Action G}

/-- Topological equivariant isomorphism of actions satisfying a given predicate. -/
def iso (P : Action G → Prop) : Setoid {X : Action G // P X} where
  r X Y := Nonempty (Action.Match X.val Y.val)
  iseqv := {
    refl := fun _ ↦ ⟨ContinuousLinearMap.id ℂ _,fun _ _ ↦ rfl,
      Topology.IsEmbedding.id,Function.surjective_id⟩
    symm := fun h ↦ ⟨inverse h.some⟩
    trans := fun a b ↦ ⟨compose a.some b.some⟩ }

/-- The quotient uses the space of all actions, before choosing representatives. -/
abbrev Classes (P : Action G → Prop) := Quotient (iso P)

structure Representatives (P : Action G → Prop) (π : U → Action G) : Prop where
  member : ∀ x, P (π x)
  simple : ∀ X, P X → X.Simple
  onto : ∀ X, P X → ∃ x, Nonempty (Action.Match X (π x))
  separate : ∀ x y, Nonempty (Action.Match (π x) (π y)) → x = y

namespace Representatives
variable (r : Representatives P π)

def cls (x : U) : Classes P := Quotient.mk (iso P) ⟨π x,r.member x⟩

theorem bijective : Function.Bijective r.cls := by
  constructor
  · intro x y h
    exact r.separate x y (Quotient.exact h)
  · intro q
    induction q using Quotient.inductionOn with
    | _ X =>
      obtain ⟨x,⟨f⟩⟩ := r.onto X.val X.property
      exact ⟨x,Quotient.sound (show Nonempty (Action.Match (π x) X.val) from ⟨inverse f⟩)⟩

def equivalence : U ≃ Classes P := Equiv.ofBijective _ r.bijective

include r in
theorem count_and_form {n : Option ℕ} (hc : n = some (Nat.card U))
    (hu : ∀ x, Unitarizable (π x)) :
    n = some (Nat.card (Classes P)) ∧ ∀ X, P X → Unitarizable X := by
  rw [← Nat.card_congr r.equivalence]
  refine ⟨hc,?_⟩
  intro X h
  obtain ⟨x,⟨f⟩⟩ := r.onto X h
  exact matched_unitary f (r.simple X h) (hu x)

end Representatives
end Paper

end BMSZ.Theory
