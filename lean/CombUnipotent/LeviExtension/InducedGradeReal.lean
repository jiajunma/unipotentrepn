import CombUnipotent.LeviExtension.InducedGradeBracket
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The half commutator is a real skew matrix of degree two. -/
theorem radical_slice_bracket (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : ∀ a b, C (a * b) = C a * C b) (hs : ∀ a b, s (a * b) = s b * s a) (x y : Matrix κ κ ℂ) (hx : radicalSlice l 1 C s x) (hy : radicalSlice l 1 C s y)  : radicalSlice l 2 C s (radicalBracket x y) := by
  refine ⟨radical_grade_bracket l x y hx.1 hy.1, ?_, ?_⟩
  · change C ((2 : ℝ)⁻¹ • (x * y - y * x)) =
      (2 : ℝ)⁻¹ • (x * y - y * x)
    rw [map_smul, map_sub, hc, hc, hx.2.1, hy.2.1]
  · change s ((2 : ℝ)⁻¹ • (x * y - y * x)) =
      -((2 : ℝ)⁻¹ • (x * y - y * x))
    rw [map_smul, map_sub, hs, hs, hx.2.2, hy.2.2,
      neg_mul_neg, neg_mul_neg, ← neg_sub, smul_neg]

end BMSZ.Theory.LeviExtension
