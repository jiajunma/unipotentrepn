import CombUnipotent.Theory.JAMSReflectedIntervals

/-! # The interior contribution and the additional symplectic endpoint -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Finset

theorem sum_open_row {n : ℕ} (d : Fin n → ℂ) (hd : ∀ j : Fin n, d j.rev = -d j) (i : Fin n) (hi :
    i.val < n / 2) :
    (∑ j ∈ Ioo i i.rev, (d i - d j)) = (((n : ℤ) - 2 - 2 * (i.val : ℤ) : ℤ) : ℂ) * d i := by
  rw [Finset.sum_sub_distrib, interior_sum d hd i, sub_zero, Finset.sum_const,
    nsmul_eq_mul]
  have h := congrArg (fun z : ℤ => (z : ℂ)) (interior_count i hi)
  apply congrArg (fun z : ℂ => z * d i)
  simpa using h

theorem empty_classical_columns {f : Family} {n : ℕ} (i : Fin n) (hi : ¬ i.val < n / 2) :
    classicalColumns f i = ∅ := by
  have h : ¬ i < i.rev := fun hir => hi ((first_half_iff i).mpr hir)
  unfold classicalColumns
  rw [if_neg (fun hf => h hf.2)]
  ext j
  simp only [Finset.mem_Ioo]
  constructor
  · intro hj
    exact (h (lt_trans hj.1 hj.2)).elim
  · intro hj
    simp at hj

theorem classical_columns_sum {f : Family} {n : ℕ} (d : Fin n → ℂ) (hd : ∀ j : Fin n, d j.rev = -d
    j) (i : Fin n) (hi : i.val < n / 2) :
    (∑ j ∈ classicalColumns f i, (d i - d j)) = (∑ j ∈ Ioo i i.rev, (d i - d j)) + if f =
      .symplectic then 2 * d i else 0 := by
  have hir : i < i.rev := (first_half_iff i).mp hi
  by_cases hf : f = .symplectic
  · have hnot : i.rev ∉ Ioo i i.rev := by
      simp
    rw [show classicalColumns f i = insert i.rev (Ioo i i.rev) by
      simp [classicalColumns, hf, hir]]
    rw [Finset.sum_insert hnot, hd i, if_pos hf]
    ring
  · have hcols : classicalColumns f i = Ioo i i.rev := by
      simp [classicalColumns, hf]
    rw [hcols, if_neg hf, add_zero]

theorem twiceRho_classical {f : Family} {n : ℕ} (hc : classicalSize f n) (i : Fin n) :
    (f.twiceRho n i.val : ℂ) = (((n : ℤ) - 2 - 2 * (i.val : ℤ) : ℤ) : ℂ) + if f = .symplectic
      then 2 else 0 := by
  rcases hc with h | ⟨h, _⟩
  · subst f
    simp [Family.twiceRho] <;> push_cast <;> ring
  · subst f
    simp [Family.twiceRho] <;> push_cast <;> ring

end BMSZ.Theory.Paper.JAMS.Family
