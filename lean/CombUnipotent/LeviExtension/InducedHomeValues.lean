import CombUnipotent.LeviExtension.InducedHomeProduct
import CombUnipotent.LeviExtension.InducedHomeFactor
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Both readings of a parabolic matrix lie in the specified subspaces. -/
theorem levi_home_values (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1)
    (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1)
    (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x))
    (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x))
    (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a)
    (X Z : Submodule ℝ (Matrix κ κ ℂ))
    (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x)
    (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x)
    (p : Matrix κ κ ℂ) (hp : leviParabolic l C s p) :
    leviBlock l 1 (leviHalfSkew s (s (leviBlock l 0 p) * p)) ∈ X ∧
      leviBlock l 2 (leviHalfSkew s (s (leviBlock l 0 p) * p)) ∈ Z := by
  obtain ⟨d, a, hd, rfl⟩ := levi_home_product l hl C s hc hs hgC hgs hC hS X Z hX hZ p hp
  have hf := levi_home_factor l C s hs hS d hd X Z hX hZ a
  rw [hf.1, hf.2]
  exact ⟨a.1.property, a.2.property⟩

end BMSZ.Theory.LeviExtension
