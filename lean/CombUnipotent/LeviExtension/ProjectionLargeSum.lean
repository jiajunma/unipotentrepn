import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-! # Sufficiently long sums of homogeneous components -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Module MvPolynomial
open scoped TensorProduct

/-- The sum through any strict degree bound recovers the polynomial. -/
theorem projection_large_sum (p : MvPolynomial (Fin 2) ℂ) (N : ℕ) (h : p.totalDegree < N) :
  (∑ i ∈ Finset.range N, homogeneousComponent i p) = p := by
  calc
    (∑ i ∈ Finset.range N, homogeneousComponent i p) = ∑ i ∈ Finset.range (p.totalDegree + 1), homogeneousComponent i p := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt h))
      intro i _ hi
      rw [Finset.mem_range] at hi
      exact homogeneousComponent_eq_zero _ _ (by omega)
    _ = p := sum_homogeneousComponent p

end BMSZ.Theory.LeviExtension.CompactLift
