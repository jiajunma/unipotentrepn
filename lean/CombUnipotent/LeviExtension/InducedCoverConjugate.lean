import CombUnipotent.LeviExtension.InducedCoverChoice
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The power lift commutes with a given real linear coordinate action. -/
theorem radical_power_conjugate (ρ : H →* M) (d : ℕ) (hc : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ d = 1) (n : E → M) (s : E → H) (hs : ∀ x, ρ (s x) = n x) (g : H) (A : E →ₗ[ℝ] E) (hA : ∀ y, ρ g * n y * ρ g⁻¹ = n (A y)) (x : E) : g * radicalPower s d x * g⁻¹ = radicalPower s d (A x) := by
  have ha : ρ (g * s ((d : ℝ)⁻¹ • x) * g⁻¹) = n ((d : ℝ)⁻¹ • A x) := by
    simp only [map_mul, hs, hA, map_smul]
  have h := radical_power_choice ρ d hc he n s hs (A x)
    (g * s ((d : ℝ)⁻¹ • x) * g⁻¹) ha
  rw [conj_pow] at h
  change g * (s ((d : ℝ)⁻¹ • x)) ^ d * g⁻¹ = radicalPower s d (A x)
  exact h.symm

end BMSZ.Theory.LeviExtension
