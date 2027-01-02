import CombUnipotent.LeviExtension.InducedHomeIdentify
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Reading after multiplication returns the original radical coordinate. -/
theorem levi_home_retract (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : s 1 = 1) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (L : Subgroup H) (P : Subgroup H) (hL : ∀ g, g ∈ L ↔ leviDiagonal l C s (ρ g)) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (r : P → X × Z) (hread : ∀ p : P, leviBlock l 1 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val))) = (r p).1.val ∧ leviBlock l 2 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val))) = (r p).2.val) (g : L) (a : X × Z) (hy : g.val * w a ∈ P) :
    r ⟨g.val * w a, hy⟩ = a := by
  refine levi_home_identify l C s hs hS X Z hX hZ ρ P r hread
    ⟨g.val * w a, hy⟩ (ρ g.val) ((hL g.val).mp g.property) a ?_
  change ρ (g.val * w a) = ρ g.val * radicalChart X Z a
  rw [map_mul, hw]

end BMSZ.Theory.LeviExtension
