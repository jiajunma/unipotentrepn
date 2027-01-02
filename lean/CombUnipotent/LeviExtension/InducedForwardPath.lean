import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.Theory.InducedUnitaryHaar

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Classical Topology Matrix Matrix.Norms.Elementwise
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {H J : Type} [Group H] [Group J]

/-- The compact factor equals the inverse product on a full neighbourhood. -/
theorem levi_forward_path (g p c : ℝ → H) (hg : g 0 = 1) (hp : p 0 = 1) (hc : c 0 = 1) (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t = p t * c t) : ∀ᶠ t in 𝓝 (0 : ℝ), c t = (p t)⁻¹ * g t := by
  refine (eventually_nhdsWithin_iff.mp he).mono ?_
  intro t ht
  by_cases h : t = 0
  · subst t
    simp only [hg, hp, hc, inv_one, one_mul]
  · have hne : t ∈ ({0} : Set ℝ)ᶜ := h
    rw [ht hne, inv_mul_cancel_left]

end BMSZ.Theory.LeviExtension
