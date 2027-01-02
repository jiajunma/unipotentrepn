import CombUnipotent.LeviExtension.InducedAxisRestrict
import CombUnipotent.LeviExtension.InducedAxisSlice
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Diagonal conjugation acts linearly on both real skew slices. -/
theorem levi_action_coordinates (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) : ∃ A : (X × Z) →ₗ[ℝ] (X × Z), (∀ a : X × Z, (A a).1.val = leviSandwich d (s d) a.1.val ∧ (A a).2.val = leviSandwich d (s d) a.2.val) := by
  refine levi_action_restrict d (s d) X Z ?_ ?_
  · intro x hx
    exact (hX (leviSandwich d (s d) x)).mpr
      (levi_action_slice l C s hc hs hgs hC hS d hd 1 x ((hX x).mp hx))
  · intro z hz
    exact (hZ (leviSandwich d (s d) z)).mpr
      (levi_action_slice l C s hc hs hgs hC hS d hd 2 z ((hZ z).mp hz))

end BMSZ.Theory.LeviExtension
