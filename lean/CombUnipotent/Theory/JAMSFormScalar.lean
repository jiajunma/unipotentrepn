import CombUnipotent.Theory.JAMSFormVerma

/-! # The ordered contraction in the full invariant kernel -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem form_quadratic_kernel {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (hl :
    l.length = n / 2) :
    formQuadratic hc - algebraMap ℂ (f.U n) (formScalar f n l) ∈ f.kernel n l := by
  rw [kernel_iff_fixed]
  refine ⟨form_difference_fixed hc _, ?_⟩
  rw [← form_eigenvalue_shift hc l, ordered_quadratic_expression hc, formEigenvalue, map_add, add_sub_add_comm]
  apply Submodule.add_mem
  · exact projected_diagonal_sum hc hl
  · apply left_sum
    intro i
    apply left_sum
    intro j
    by_cases hij : i < j
    · rw [if_pos hij, if_pos hij]
      exact projected_pair_relation hc hl hij
    · rw [if_neg hij, if_neg hij, map_zero, sub_zero]
      exact Submodule.zero_mem _

end BMSZ.Theory.Paper.JAMS.Family
