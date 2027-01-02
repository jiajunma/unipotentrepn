import CombUnipotent.LeviExtension.InducedLeviExists
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Factor a parabolic matrix through the two actual subspaces. -/
theorem levi_home_product (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (p : Matrix κ κ ℂ) (hp : leviParabolic l C s p) : ∃ (d : Matrix κ κ ℂ) (a : X × Z), leviDiagonal l C s d ∧ p = d * radicalChart X Z a := by
  obtain ⟨d, x, z, hd, hx, hz, hpx⟩ :=
    levi_exists_factorization l hl C s hc hs hgC hgs hC hS p hp
  refine ⟨d, (⟨x, (hX x).mpr hx⟩, ⟨z, (hZ z).mpr hz⟩), hd, ?_⟩
  change p = d * radicalMatrix x z
  exact hpx

end BMSZ.Theory.LeviExtension
