import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedForwardInverse
import CombUnipotent.LeviExtension.InducedForwardPath
import CombUnipotent.LeviExtension.InducedFrameProduct

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology Matrix Matrix.Norms.Elementwise
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {H J : Type} [Group H] [Group J]

/-- The compact matrix velocity is the difference of the ambient and parabolic velocities. -/
theorem levi_forward_compact (ρ : H →* (Matrix κ κ ℂ)) (g p c : ℝ → H) (hg : g 0 = 1) (hp : p 0 = 1) (hc : c 0 = 1) (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t = p t * c t) (U B : Matrix κ κ ℂ) (hf : ∀ i j : κ, HasDerivAt (fun t : ℝ => ρ (p t) i j) (U i j) 0) (hb : ∀ i j : κ, HasDerivAt (fun t : ℝ => ρ (g t) i j) (B i j) 0) : ∀ i j : κ, HasDerivAt (fun t : ℝ => ρ (c t) i j) ((B - U) i j) 0 := by
  intro i j
  have h := frame_product_derivative (fun t => ρ (p t)⁻¹) (fun t => ρ (g t)) (-U) B
    (levi_forward_inverse ρ p U hp hf) hb i j
  simp only [hp, hg, inv_one, map_one, mul_one, one_mul, add_comm (-U), ← sub_eq_add_neg] at h
  apply h.congr_of_eventuallyEq
  apply (levi_forward_path g p c hg hp hc he).mono
  intro t ht
  have ht' : ρ (c t) = ρ (p t)⁻¹ * ρ (g t) := by
    rw [ht]
    exact map_mul ρ _ _
  first
  | exact (congrArg (fun M : Matrix κ κ ℂ => M i j) ht').symm
  | exact congrArg (fun M : Matrix κ κ ℂ => M i j) ht'

end BMSZ.Theory.LeviExtension
