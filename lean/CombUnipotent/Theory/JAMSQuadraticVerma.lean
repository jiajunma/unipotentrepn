import CombUnipotent.Theory.JAMSQuadratic
import CombUnipotent.Theory.JAMSQuadraticRelations
import CombUnipotent.Theory.JAMSQuadraticRelationsIdentities
import CombUnipotent.Theory.JAMSQuadraticRelationsProofs

/-! # The quadratic element modulo the actual linear Verma relations -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Quadratic

open Matrix UniversalEnvelopingAlgebra

variable {n : ℕ}

/-- The entries in the paper are doubled before the shift. -/
def shifted (l : List ℤ) (i : Fin n) : ℂ :=
  ((l.getD i.val 0 - Family.linear.twiceRho n i.val : ℤ) : ℂ) / 2

theorem diagonal_weight {l : List ℤ} (hl : l.length = n) (i : Fin n) :
    Family.weight l (entry i i) = shifted l i := by
  unfold Family.weight
  rw [Finset.sum_eq_single i]
  · have hi : i.val < l.length := hl.symm ▸ i.isLt
    rw [if_pos hi]
    change shifted l i * Matrix.single i i (1 : ℂ) i i = _
    simp
  · intro j _ hj
    have hz : (entry i i).val j j = 0 := by
      change Matrix.single i i (1 : ℂ) j j = _
      simp [Matrix.single, hj, hj.symm]
    simp only [hz, mul_zero, ite_self]
  · simp

theorem raising_weight (l : List ℤ) {i j : Fin n} (hij : i < j) :
    Family.weight l (entry i j) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  have h : (entry i j).val k k = 0 := by
    change Matrix.single i j (1 : ℂ) k k = _
    by_cases hi : k = i
    · subst k
      simp [Matrix.single, hij.ne, hij.ne']
    · simp [Matrix.single, hi, Ne.symm hi]
  simp only [h, mul_zero, ite_self]

theorem diagonal_relation {l : List ℤ} (hl : l.length = n) (i : Fin n) :
    generator i i - algebraMap ℂ (Family.linear.U n) (shifted l i) ∈
      Family.linear.verma n l := by
  apply Submodule.subset_span
  exact ⟨entry i i, unit_triangular i i le_rfl, by rw [diagonal_weight hl]; rfl⟩

theorem raising_relation (l : List ℤ) {i j : Fin n} (hij : i < j) :
    generator i j ∈ Family.linear.verma n l := by
  apply Submodule.subset_span
  exact ⟨entry i j, unit_triangular i j hij.le, by
    rw [raising_weight l hij, map_zero, sub_zero]; rfl⟩

/-- An ordered pair contributes one Cartan difference on the highest line. -/
theorem pair_relation {l : List ℤ} (hl : l.length = n) {i j : Fin n} (hij : i < j) :
    generator i j * generator j i + generator j i * generator i j -
      algebraMap ℂ (Family.linear.U n) (shifted l i - shifted l j) ∈
        Family.linear.verma n l := by
  apply left_raise_lower _ _ _ _ _ _ _ (raising_relation l hij)
    (diagonal_relation hl i) (diagonal_relation hl j)
  simpa only [ite_true] using generator_bracket i j j i

/-- The same polynomial will evaluate the Casimir on a highest weight vector. -/
def eigenvalue (μ : Fin n → ℂ) : ℂ :=
  (∑ i, μ i ^ 2) + ∑ i, ∑ j, if i < j then μ i - μ j else 0

theorem quadratic_relation {l : List ℤ} (hl : l.length = n) :
    casimir n - algebraMap ℂ (Family.linear.U n) (eigenvalue (n := n) (shifted l)) ∈
      Family.linear.verma n l := by
  unfold casimir eigenvalue
  rw [upper_triangle_sum (fun i j ↦ generator i j * generator j i), map_add,
    add_sub_add_comm]
  apply Submodule.add_mem
  · apply left_sum
    exact fun i ↦ left_scalar_square _ _ _ (diagonal_relation hl i)
  · apply left_sum
    intro i
    apply left_sum
    intro j
    by_cases hij : i < j
    · rw [if_pos hij, if_pos hij]
      exact pair_relation hl hij
    · rw [if_neg hij, if_neg hij, map_zero, sub_zero]
      exact Submodule.zero_mem _

end BMSZ.Theory.Paper.JAMS.Quadratic
