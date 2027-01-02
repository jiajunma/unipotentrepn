import CombUnipotent.LeviExtension.InducedHomeProduct
import CombUnipotent.LeviExtension.InducedHomeIdentify
import CombUnipotent.LeviExtension.InducedHomeCancel
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The residual factor belongs to the actual diagonal subgroup on every sheet. -/
theorem levi_home_return (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (L : Subgroup H) (P : Subgroup H) (hL : ∀ g, g ∈ L ↔ leviDiagonal l C s (ρ g)) (hP : ∀ g, g ∈ P ↔ leviParabolic l C s (ρ g)) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (r : P → X × Z) (hread : ∀ p : P, leviBlock l 1 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val))) = (r p).1.val ∧ leviBlock l 2 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val))) = (r p).2.val) (p : P) : p.val * (w (r p))⁻¹ ∈ L := by
  obtain ⟨d, a, hd, he⟩ :=
    levi_home_product l hl C s hc hs hgC hgs hC hS X Z hX hZ (ρ p.val)
      ((hP p.val).mp p.property)
  have hra : r p = a :=
    levi_home_identify l C s hs hS X Z hX hZ ρ P r hread p d hd a he
  apply (hL _).mpr
  have hcancel : ρ (p.val * (w (r p))⁻¹) = d := by
    apply levi_home_cancel ρ p.val (w (r p)) d
    rw [hw, hra]
    exact he
  rw [hcancel]
  exact hd

end BMSZ.Theory.LeviExtension
