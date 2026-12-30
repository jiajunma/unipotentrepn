import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-! # Degree after deleting one variable -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Module MvPolynomial
open scoped TensorProduct

/-- Deleting a variable with positive exponent lowers total degree by one. -/
theorem degree_after_deleting (i : Fin 2) (d : Fin 2 →₀ ℕ) (hi : i ∈ d.support) :
  (d - Finsupp.single i 1).degree + 1 = d.degree := by
  have he : Finsupp.single i 1 ≤ d := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have h := congrArg (fun z : Fin 2 →₀ ℕ ↦ z.degree) (tsub_add_cancel_of_le he)
  rw [_root_.map_add, Finsupp.degree_single] at h
  exact h

end BMSZ.Theory.LeviExtension.CompactLift
