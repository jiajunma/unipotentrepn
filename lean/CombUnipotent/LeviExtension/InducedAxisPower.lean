import CombUnipotent.LeviExtension.InducedCoverConjugate
import CombUnipotent.LeviExtension.InducedAxisProject
import CombUnipotent.LeviExtension.InducedAxisChart
import CombUnipotent.LeviExtension.InducedLeviRight
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The linear action lifts under every element over the diagonal. -/
theorem levi_action_power (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (A : (X × Z) →ₗ[ℝ] (X × Z)) (hA : (∀ a : X × Z, (A a).1.val = leviSandwich d (s d) a.1.val ∧ (A a).2.val = leviSandwich d (s d) a.2.val)) (ρ : H →* (Matrix κ κ ℂ)) (k : ℕ) (hcen : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ k = 1) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (g : H) (hg : ρ g = d) (a : X × Z) : g * radicalPower w k a * g⁻¹ = radicalPower w k (A a) := by
  apply radical_power_conjugate ρ k hcen he (radicalChart X Z) w hw g A
  intro y
  rw [hg, levi_action_project l C s d hd ρ g hg]
  exact levi_action_chart d (s d) hd.2.2 (levi_diagonal_right l C s d hd) X Z A hA y

end BMSZ.Theory.LeviExtension
