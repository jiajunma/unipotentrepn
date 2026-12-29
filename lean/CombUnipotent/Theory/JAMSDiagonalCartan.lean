import CombUnipotent.Theory.JAMSDiagonalElements
import CombUnipotent.Theory.JAMSClassicalEntries

/-! # The diagonal Cartan and its centralizer in matrix coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem diagonal_cartan (f : Family) (n : ℕ) :
    (matrixDiagonal f n).IsCartanSubalgebra := by
  refine { nilpotent := ?_, self_normalizing := ?_ }
  · letI := matrix_diagonal_abelian f n
    infer_instance
  · apply le_antisymm
    · intro x hx
      rw [mem_matrix_diagonal]
      apply diagonal_detects (x := x) (y := regularDiagonal f n)
      · exact (mem_matrix_diagonal _).mp (regular_mem_diagonal f n)
      · exact regular_diagonal_injective f n
      · exact (mem_matrix_diagonal _).mp
          (((matrixDiagonal f n).mem_normalizer_iff x).mp hx _ (regular_mem_diagonal f n))
    · exact (matrixDiagonal f n).le_normalizer

theorem regular_centralizer {f : Family} {n : ℕ} (x : f.Lie n) :
    ⁅x, regularDiagonal f n⁆ = 0 ↔ x ∈ matrixDiagonal f n := by
  rw [mem_matrix_diagonal x]
  constructor
  · intro h
    apply diagonal_detects (y := regularDiagonal f n)
    · exact (mem_matrix_diagonal _).mp (regular_mem_diagonal f n)
    · exact regular_diagonal_injective f n
    · rw [h]
      exact Matrix.isDiag_zero
  · intro hx
    apply coordinate_diagonal_commutes hx
    exact (mem_matrix_diagonal _).mp (regular_mem_diagonal f n)

theorem classical_diagonal_rev {f : Family} {n : ℕ} (hc : classicalSize f n) (x : f.Lie n) (i : Fin
    n) :
    x.val i.rev i.rev = -x.val i i := by
  have h := (classical_entry x.val).mp x.property i i
  have hg : gramSign f i ≠ 0 := by
    intro h0
    have hsq := gram_sign_sq hc i
    have h01 : (0 : ℂ) = 1 := by simpa [h0] using hsq
    exact zero_ne_one h01
  rw [← mul_neg] at h
  have h' : x.val i i = -x.val i.rev i.rev := mul_left_cancel₀ hg h
  simpa using (congrArg (fun z : ℂ => -z) h').symm

theorem diagonal_part_mem {f : Family} {n : ℕ} (x : f.Lie n) :
    Matrix.diagonal (Matrix.diag x.val) ∈ skewAdjointMatricesLieSubalgebra (f.gram n) := by
  apply (classical_entry _).mpr
  intro i j
  by_cases h : i = j
  · subst j
    simpa [Matrix.diagonal_apply_eq, Matrix.diag_apply] using
      (classical_entry x.val).mp x.property i i
  · have hrev : j.rev ≠ i.rev := by
      intro h'
      apply h
      have h'' := congrArg Fin.rev h'
      simpa using h''.symm
    simp [Matrix.diagonal, h, Ne.symm h, hrev, Ne.symm hrev]

end BMSZ.Theory.Paper.JAMS.Family
