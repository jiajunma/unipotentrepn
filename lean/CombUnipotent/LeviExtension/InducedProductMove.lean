import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- Moving a lift to the left uses the inverse real coordinate action. -/
theorem levi_product_move (L : Subgroup H) (w : E → H) (A : L → E ≃ₗ[ℝ] E) (ha : ∀ t : L, ∀ a, t.val * w a * t.val⁻¹ = w (A t a)) (t : L) (a : E) : w a * t.val = t.val * w ((A t).symm a) := by
  have h := ha t ((A t).symm a)
  rw [LinearEquiv.apply_symm_apply] at h
  simp only [← h, mul_assoc, inv_mul_cancel, mul_one]

end BMSZ.Theory.LeviExtension
