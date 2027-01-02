import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- A stable pair of subspaces has a real linear coordinate action. -/
theorem levi_action_restrict (d r : Matrix κ κ ℂ)
    (X Z : Submodule ℝ (Matrix κ κ ℂ))
    (hx : ∀ x ∈ X, leviSandwich d r x ∈ X)
    (hz : ∀ z ∈ Z, leviSandwich d r z ∈ Z) :
    ∃ A : (X × Z) →ₗ[ℝ] (X × Z),
      (∀ a : X × Z, (A a).1.val = leviSandwich d r a.1.val ∧ (A a).2.val = leviSandwich d r a.2.val) := by
  refine ⟨LinearMap.prodMap ((leviSandwich d r).restrict (p := X) (q := X) hx)
    ((leviSandwich d r).restrict (p := Z) (q := Z) hz), ?_⟩
  intro a
  exact ⟨rfl, rfl⟩

end BMSZ.Theory.LeviExtension
