import CombUnipotent.LeviExtension.InducedAxisInverse
import CombUnipotent.LeviExtension.InducedAxisCoordinates
import CombUnipotent.LeviExtension.InducedAxisAdjoint
import CombUnipotent.LeviExtension.InducedAxisCompose
import CombUnipotent.LeviExtension.InducedLeviRight
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The linear action on the two coordinates is bijective. -/
theorem levi_action_bijective (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (A : (X × Z) →ₗ[ℝ] (X × Z)) (hA : (∀ a : X × Z, (A a).1.val = leviSandwich d (s d) a.1.val ∧ (A a).2.val = leviSandwich d (s d) a.2.val)) : Function.Bijective A := by
  have hi := levi_action_inverse l C s hc hs hgs hC hS d hd
  obtain ⟨B, hB⟩ := levi_action_coordinates l C s hc hs hgs hC hS (s d) hi X Z hX hZ
  rw [levi_action_adjoint_inverse l C s hs hS d hd] at hB
  constructor
  · exact Function.LeftInverse.injective (fun a =>
      levi_action_compose d (s d) hd.2.2 X Z A hA B hB a)
  · intro a
    exact ⟨B a, levi_action_compose (s d) d (levi_diagonal_right l C s d hd) X Z B hB A hA a⟩

end BMSZ.Theory.LeviExtension
