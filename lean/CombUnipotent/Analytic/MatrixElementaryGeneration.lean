import CombUnipotent.Analytic.MatrixGeneration
import CombUnipotent.Analytic.MatrixPhases

/-! # Generation along adjacent pairs and diagonal gradings -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_generate_chain {n : ℕ} (K : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hd : ∀ i, Matrix.single i i (1 : ℂ) ∈ K)
    (hu : ∀ i j : Fin n, j.val = i.val + 1 → Matrix.single i j (1 : ℂ) ∈ K)
    (hl : ∀ i j : Fin n, i.val = j.val + 1 → Matrix.single i j (1 : ℂ) ∈ K) :
    K = ⊤ := by
  have haux : ∀ k : ℕ, ∀ i j : Fin n, i.val ≤ j.val → j.val ≤ i.val + k →
      Matrix.single i j (1 : ℂ) ∈ K ∧ Matrix.single j i (1 : ℂ) ∈ K := by
    intro k
    induction k with
    | zero =>
        intro i j hij hj
        have h : i = j := Fin.ext (by omega)
        subst j
        exact ⟨hd i, hd i⟩
    | succ k ih =>
        intro i j hij hj
        by_cases hval : i.val = j.val
        · have h : i = j := Fin.ext hval
          subst j
          exact ⟨hd i, hd i⟩
        · have hjn := j.isLt
          obtain ⟨m, hm⟩ : ∃ m : Fin n, m.val = i.val + 1 := by
            exact ⟨⟨i.val + 1, by omega⟩, rfl⟩
          have hmij : m.val ≤ j.val := by omega
          have hjmk : j.val ≤ m.val + k := by omega
          obtain ⟨h1, h2⟩ := ih m j hmij hjmk
          have hne : i ≠ j := by
            intro h
            apply hval
            rw [h]
          exact ⟨matrix_subalgebra_path (i := i) (j := m) (k := j) K hne (hu i m hm) h1,
            matrix_subalgebra_path (i := j) (j := m) (k := i) K (Ne.symm hne) h2 (hl m i hm)⟩
  apply matrix_subalgebra_singles K
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  rcases le_total i.val j.val with h | h
  · exact (haux n i j h (by omega)).1
  · exact (haux n j i h (by omega)).2

theorem matrix_scalar_grading {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ℂ) :
    threeWeightSpan (Matrix.scalar ι z) = ⊤ := by
  apply matrix_subalgebra_singles
  intro i j
  apply LieSubalgebra.subset_lieSpan
  left
  change ⁅Matrix.diagonal (fun _ => z), Matrix.single i j (1 : ℂ)⁆ = 0
  rw [matrix_single_weight]
  simp

theorem matrix_entry_diagonal_grade {ι : Type*} [Fintype ι] [DecidableEq ι] (d e : ι → ℂ) :
    Matrix.diagonal e ∈ threeWeightSpan (Matrix.diagonal d) := by
  apply LieSubalgebra.subset_lieSpan
  left
  change Matrix.diagonal d * Matrix.diagonal e - Matrix.diagonal e * Matrix.diagonal d = 0
  simp only [Matrix.diagonal_mul_diagonal]
  apply sub_eq_zero.mpr
  refine congrArg (fun f : ι → ℂ => Matrix.diagonal f) ?_
  funext i
  exact mul_comm (d i) (e i)

theorem matrix_diagonal_semisimple {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    SemisimpleElement (Matrix.diagonal d) := by
  apply top_unique
  intro M _
  refine Matrix.induction_on' M (Submodule.zero_mem _)
    (fun A B hA hB => Submodule.add_mem _ hA hB) ?_
  intro i j z
  apply Submodule.subset_span
  exact ⟨d i - d j, matrix_single_weight d i j z⟩

end BMSZ.Counting.Analytic
