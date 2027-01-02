import CombUnipotent.LeviExtension.InducedAxisCoordinates
import CombUnipotent.LeviExtension.InducedAxisBijective
import CombUnipotent.LeviExtension.InducedAxisPower
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- A single bijective linear map gives the coordinate action of every lift of a real diagonal. -/
theorem levi_action_lift (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (k : ℕ) (hcen : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ k = 1) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) : ∃ A : (X × Z) →ₗ[ℝ] (X × Z), Function.Bijective A ∧ (∀ a : X × Z, (A a).1.val = leviSandwich d (s d) a.1.val ∧ (A a).2.val = leviSandwich d (s d) a.2.val) ∧ ∀ g : H, ρ g = d → ∀ a : X × Z, g * radicalPower w k a * g⁻¹ = radicalPower w k (A a) := by
  obtain ⟨A, hA⟩ := levi_action_coordinates l C s hc hs hgs hC hS d hd X Z hX hZ
  have hbij := levi_action_bijective l C s hc hs hgs hC hS d hd X Z hX hZ A hA
  refine ⟨A, hbij, hA, ?_⟩
  intro g hg a
  exact levi_action_power l C s d hd X Z A hA ρ k hcen he w hw g hg a

end BMSZ.Theory.LeviExtension
