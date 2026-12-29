import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Tactic.Linarith

/-! # Compact unitary subsets and skew exponentials -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Matrix

theorem norm_column_le {m : ℕ} (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (h : ∑ i, f i * f i = 1)
    (i : Fin m) :
    f i ≤ 1 := by
  have hi : f i * f i ≤ ∑ j, f j * f j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hf j) (hf j)) (Finset.mem_univ i)
  rw [h] at hi
  nlinarith [hf i]

theorem skew_real_exponential {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [ContinuousStar R] [StarModule ℝ R] {A : R} (h : star A = -A) (t : ℝ) :
    NormedSpace.exp (t • A) ∈ unitary R := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  exact skewAdjoint.mem_iff.mpr (by rw [star_smul, h, star_trivial, smul_neg])

end BMSZ.Theory.Paper.JAMS.Minimal
