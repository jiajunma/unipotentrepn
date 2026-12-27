import CombUnipotent.Theory.MixedParameterMatrixPermutation

/-! # Compact matrix groups over the real numbers and quaternions -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {R : Type} [NormedDivisionRing R] [StarRing R] [ContinuousStar R] [ProperSpace R]

/-- A common proof for real and quaternionic matrices, using the real
part of each diagonal entry of the Gram matrix. -/
theorem compact_matrix (r : R →+ ℝ) (h : r 1 = 1) (e : ∀ x, r (star x * x) = ‖x‖ ^ 2) :
    IsCompact (_root_.unitary (Matrix ι ι R) : Set (Matrix ι ι R)) := by
  have hc : IsCompact {a : Matrix ι ι R | ∀ i j, a i j ∈ Metric.closedBall (0 : R) 1} :=
    isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_closedBall _ _
  apply hc.of_isClosed_subset isClosed_unitary
  intro a ha i j
  have hs : ∑ k, ‖a k j‖ ^ 2 = 1 := by
    have hj := congrArg (fun (b : Matrix ι ι R) ↦ r (b j j)) ha.1
    simpa only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,map_sum,e,one_apply_eq,h] using hj
  have hi := Finset.single_le_sum (f := fun k ↦ ‖a k j‖ ^ 2)
    (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [Metric.mem_closedBall,dist_zero_right]
  nlinarith

theorem compact_real :
    IsCompact (_root_.unitary (Matrix ι ι ℝ) : Set (Matrix ι ι ℝ)) :=
  compact_matrix (AddMonoidHom.id ℝ) rfl (fun x ↦ by simp [sq])

theorem compact_quaternion :
    IsCompact (_root_.unitary (Matrix ι ι (Quaternion ℝ)) : Set (Matrix ι ι (Quaternion ℝ))) := by
  let r : Quaternion ℝ →+ ℝ :=
    { toFun := fun x ↦ x.re
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  apply compact_matrix r rfl
  intro x
  rw [Quaternion.star_mul_self]
  exact (Quaternion.normSq_eq_norm_mul_self x).trans (sq _).symm

end Segment

end BMSZ.Theory.MixedParameter
