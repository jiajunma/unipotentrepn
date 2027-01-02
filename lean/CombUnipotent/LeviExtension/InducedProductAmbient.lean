import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import CombUnipotent.LeviExtension.InducedProductMove

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- The product has the required order in the ambient group. -/
theorem levi_product_ambient (L : Subgroup H) (w : E → H) (B : E → E → E) (hw : ∀ a b, w (B a b) = w a * w b) (A : L → E ≃ₗ[ℝ] E) (ha : ∀ t : L, ∀ a, t.val * w a * t.val⁻¹ = w (A t a)) (k : L) (t : L) (a : E) (b : E) :
    k.val * w a * (t.val * w b) = (k * t).val * w (B ((A t).symm a) b) := by
  calc
    k.val * w a * (t.val * w b) =
        k.val * (w a * t.val) * w b := by
      simp only [mul_assoc]
    _ = k.val * (t.val * w ((A t).symm a)) * w b := by
      rw [levi_product_move L w A ha t a]
    _ = (k.val * t.val) * (w ((A t).symm a) * w b) := by
      simp only [mul_assoc]
    _ = (k.val * t.val) * w (B ((A t).symm a) b) := by
      rw [hw]
    _ = (k * t).val * w (B ((A t).symm a) b) := by
      rfl

end BMSZ.Theory.LeviExtension
