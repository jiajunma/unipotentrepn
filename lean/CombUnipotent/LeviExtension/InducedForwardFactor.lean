import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedForwardInverse
import CombUnipotent.LeviExtension.InducedForwardCompact
import CombUnipotent.LeviExtension.InducedForwardSkew

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology Matrix Matrix.Norms.Elementwise
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {H J : Type} [Group H] [Group J]

/-- The specified parabolic factor has the inverse derivative and the compact correction is skew. -/
theorem levi_forward_factor (ρ : H →* (Matrix κ κ ℂ)) (P K : Subgroup H) (hK : ∀ q : K, ρ q.val * (ρ q.val)ᴴ = 1) (k₀ : K) (g : ℝ → H) (p : ℝ → P) (c : ℝ → K) (hfactor : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k₀ : H)⁻¹ * g t = (p t : H) * (c t : H) * (k₀ : H)⁻¹) (h0 : p 0 = 1) (U : Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => ρ (p t).val a b) (U a b) 0) (hg : g 0 = 1) (hc₀ : c 0 = 1) (hB : ∀ i j : κ, HasDerivAt (fun t : ℝ => ρ ((k₀ : H)⁻¹ * g t * (k₀ : H)) i j) (B i j) 0) : (∀ i j : κ, HasDerivAt (fun t : ℝ => ρ (p t).val⁻¹ i j) ((-U) i j) 0) ∧ (B - U)ᴴ = -(B - U) := by
  have hp : (p 0 : H) = 1 := by simpa [h0]
  have hq : (c 0 : H) = 1 := by simpa [hc₀]
  have hinv := levi_forward_inverse ρ (fun t => (p t : H)) U hp hF
  let z : ℝ → H := fun t => (k₀ : H)⁻¹ * g t * (k₀ : H)
  have hz : z 0 = 1 := by simp [z, hg]
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), z t = (p t : H) * (c t : H) := by
    filter_upwards [hfactor] with t ht
    dsimp [z]
    rw [ht]
    simp [mul_assoc]
  have hw := levi_forward_compact ρ z (fun t => (p t : H)) (fun t => (c t : H))
    hz hp hq he U B hF hB
  refine ⟨?_, ?_⟩
  · intro i j
    exact hinv i j
  · exact levi_forward_skew (fun t => ρ (c t).val) (B - U) hw
      (by rw [hq, map_one]) (fun t => hK (c t))

end BMSZ.Theory.LeviExtension
