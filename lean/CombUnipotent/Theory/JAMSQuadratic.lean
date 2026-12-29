import CombUnipotent.Theory.JAMSMatrixCommutator
import CombUnipotent.Theory.JAMSMatrixCommutatorProofs
import CombUnipotent.Theory.JAMSMatrixCommutatorIdentities
import CombUnipotent.Theory.JAMSInvariantKernel

/-! # The quadratic central element of the linear family -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Quadratic

open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The zero Gram matrix imposes no restriction on the Lie generator. -/
def matrixLie (n : ℕ) : Mat n →ₗ[ℂ] Family.linear.Lie n where
  toFun x := ⟨x, Family.linear_full_matrix x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def entry (i j : Fin n) : Family.linear.Lie n :=
  matrixLie n (Matrix.single i j 1)

def generator (i j : Fin n) : Family.linear.U n :=
  ι ℂ (entry i j)

/-- The ordered product convention for the trace pairing. -/
def casimir (n : ℕ) : Family.linear.U n :=
  ∑ i : Fin n, ∑ j : Fin n, generator i j * generator j i

theorem lie_expansion (x : Family.linear.Lie n) :
    (∑ i, ∑ j, x.val i j • entry i j) = x := by
  have h := congrArg (matrixLie n) (matrix_unit_expansion x.val)
  simp only [map_sum, map_smul] at h
  exact h

theorem diagonal_expansion (n : ℕ) :
    ∑ i : Fin n, entry i i = matrixLie n 1 := by
  have h := congrArg (matrixLie n) (diagonal_unit_sum n)
  rw [map_sum] at h
  exact h

theorem entry_bracket (a b i j : Fin n) :
    ⁅entry a b, entry i j⁆ =
      (if b = i then entry a j else 0) - (if j = a then entry i b else 0) := by
  apply Subtype.ext
  change Matrix.single a b (1 : ℂ) * Matrix.single i j 1 -
    Matrix.single i j 1 * Matrix.single a b 1 = _
  rw [matrix_unit_product, matrix_unit_product]
  split_ifs <;> rfl

theorem generator_bracket (a b i j : Fin n) :
    generator a b * generator i j - generator i j * generator a b =
      (if b = i then generator a j else 0) - (if j = a then generator i b else 0) := by
  unfold generator
  rw [← Family.gen_lie, entry_bracket, map_sub]
  split_ifs <;> simp only [map_zero]

theorem unit_commutes (a b : Fin n) :
    generator a b * casimir n = casimir n * generator a b := by
  apply commute_sum_of_differences _ (fun i j ↦ generator i j * generator j i)
  simp only [commutator_product, generator_bracket, Finset.sum_add_distrib]
  rw [row_contraction, column_contraction]
  exact sub_add_sub_cancel _ _ _ |>.trans (sub_self _)

theorem casimir_central (n : ℕ) :
    casimir n ∈ Subalgebra.center ℂ (Family.linear.U n) := by
  apply Family.central_of_generators
  intro x
  have h : ι ℂ x = ∑ i, ∑ j, x.val i j • generator i j := by
    conv => lhs; rw [← lie_expansion x]
    simp only [map_sum, map_smul, generator]
  rw [h]
  exact commute_linear_combination (casimir n) generator x.val unit_commutes

end BMSZ.Theory.Paper.JAMS.Quadratic
