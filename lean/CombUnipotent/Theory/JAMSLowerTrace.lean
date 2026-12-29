import CombUnipotent.Theory.JAMSUpperEntries
import CombUnipotent.Theory.JAMSDagger

/-! # Strict lower entries and the solvable trace obstruction -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder
open BMSZ.Theory.Paper.JAMS.AdjointSpace

theorem strictLower_trace_pair {n : ℕ} (A : Mat n) :
    ((strictLower A)ᴴ * A).trace = ((strictLower A)ᴴ * strictLower A).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro k hk
  by_cases h : i < k <;>
    simp [Matrix.conjTranspose_apply, strictLower, Matrix.of_apply, h]

theorem lower_adjoint_witness {f : Family} {n : ℕ} (x : f.Lie n) :
    ∃ y : f.Lie n, y ∈ matrixUpper f n ∧ y.val = (strictLower x.val)ᴴ := by
  let z : f.Lie n := ⟨strictLower x.val, strictLower_mem x⟩
  refine ⟨AdjointSpace.dagger z, ?_, ?_⟩
  · change (strictLower x.val)ᴴ.IsUpperTriangular
    exact strictLower_star_upper x.val
  · rfl

theorem regular_bracket_upper {f : Family} {n : ℕ} (x : f.Lie n) (h : ⁅x,regularDiagonal f n⁆ ∈
    matrixUpper f n) :
    x ∈ matrixUpper f n := by
  change ∀ ⦃i j : Fin n⦄, j < i → x.val i j = 0
  intro i j hij
  have hy : (regularDiagonal f n).val.IsDiag :=
    (mem_matrix_diagonal (regularDiagonal f n)).mp (regular_mem_diagonal f n)
  have h0 : (⁅x, regularDiagonal f n⁆ : f.Lie n).val i j = 0 := h hij
  rw [diagonal_bracket_entry x (regularDiagonal f n) hy i j] at h0
  have hfac : (regularDiagonal f n).val j j - (regularDiagonal f n).val i i ≠ 0 := by
    intro hf
    have hval : (regularDiagonal f n).val j j = (regularDiagonal f n).val i i :=
      sub_eq_zero.mp hf
    have hji : j = i := (regular_diagonal_injective f n) hval
    exact (ne_of_lt hij) hji
  exact Or.resolve_left (mul_eq_zero.mp h0) hfac

theorem trace_pair_detects_zero {n : ℕ} {A : Mat n} (h : (Aᴴ * A).trace = 0) :
    A = 0 := by
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h

end BMSZ.Theory.Paper.JAMS.Family
