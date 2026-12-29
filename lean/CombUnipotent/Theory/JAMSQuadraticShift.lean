import CombUnipotent.Theory.JAMSQuadraticVerma

/-! # Evaluation of the quadratic element at doubled infinitesimal coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Quadratic

variable {n : ℕ}

/-- The correction term counts later minus earlier indices. -/
theorem difference_sum (μ : Fin n → ℂ) :
    (∑ i, ∑ j, if i < j then μ i - μ j else 0) =
      ∑ i, (Family.linear.twiceRho n i.val : ℂ) * μ i := by
  rw [weighted_differences, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [later_diagonal, earlier_diagonal]
  simp only [Family.twiceRho]
  push_cast
  ring

/-- The weight list and twice rho are both in the integral normalization. -/
def scalar (n : ℕ) (l : List ℤ) : ℂ :=
  (((∑ i : Fin n, (l.getD i.val 0) ^ 2 : ℤ) : ℂ) -
    ((∑ i : Fin n, (Family.linear.twiceRho n i.val) ^ 2 : ℤ) : ℂ)) / 4

theorem eigenvalue_shift (n : ℕ) (l : List ℤ) :
    eigenvalue (n := n) (shifted l) = scalar n l := by
  rw [eigenvalue, difference_sum, ← Finset.sum_add_distrib, scalar,
    Int.cast_sum, Int.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ shifted_square _ _

/-- The adjoint comparison uses the full complex group on the defining matrix. -/
theorem scalar_kernel {l : List ℤ} (hl : l.length = n) :
    casimir n - algebraMap ℂ (Family.linear.U n) (scalar n l) ∈
      Family.linear.kernel n l := by
  rw [Family.kernel_iff_fixed, Family.linear_invariants_eq_center]
  refine ⟨(Subalgebra.center ℂ (Family.linear.U n)).sub_mem (casimir_central n)
    (Subalgebra.algebraMap_mem _ _), ?_⟩
  rw [← eigenvalue_shift]
  exact quadratic_relation hl

end BMSZ.Theory.Paper.JAMS.Quadratic
