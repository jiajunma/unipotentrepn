import CombUnipotent.Theory.MixedParameterLinearModular
import CombUnipotent.Theory.MixedParameterRowReduction

/-! # Two-sided Haar measure and the block compact factorization -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {ι : Type} [Fintype ι]
    {R : Type} [NormedDivisionRing R] [StarRing R] [NormedAlgebra ℝ R]
    (hs : ∀ x : R, x * star x = algebraMap ℝ R (‖x‖ ^ 2))

variable [DecidableEq ι] [LocallyCompactSpace (GL ι R)] [SecondCountableTopology (GL ι R)]

omit [StarRing R] in
theorem central_modular : Central (Measure.modularCharacter (G := GL ι R)) := by
  intro r
  apply center_one
  intro g
  apply Units.ext
  change g.val * (realDiag ι R _).val = (realDiag ι R _).val * g.val
  rw [realDiag_val]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  exact (Algebra.commutes r.val (g.val i j)).symm

variable {α : Type} [LinearOrder α] (a : ι → α)
variable (b : Subgroup (GL ι R)) (hb : ∀ g : GL ι R, g.val.BlockTriangular a → g ∈ b)

include hs hb in
theorem triangular [CompactSpace (embed ι R).range] (g : GL ι R) :
    (∃ p : b, ∃ k : (embed ι R).range, p.val * k.val = g) ∧ Measure.modularCharacter g = 1 :=
  factor hs a b hb _ central_modular (compact_one _) g

theorem real_norm (x : ℝ) : x * star x = algebraMap ℝ ℝ (‖x‖ ^ 2) := by simp [sq]
theorem quaternion_norm (x : Quaternion ℝ) :
    x * star x = algebraMap ℝ (Quaternion ℝ) (‖x‖ ^ 2) := by
  rw [Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,sq]
  rfl

end Reduction
end BMSZ.Theory.MixedParameter.Segment
