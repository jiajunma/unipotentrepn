import CombUnipotent.Theory.JAMSSlotMatrices

/-! # Representatives of nonzero strict upper entries -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem orthogonal_antidiag_zero {n : ℕ} (x : Family.orthogonal.Lie n) (i : Fin n) :
    x.val i i.rev = 0 := by
  have h := (classical_entry (f := Family.orthogonal) x.val).mp x.property i i.rev
  simp only [orthogonal_sign, one_mul, Fin.rev_rev] at h
  linear_combination (1 / 2 : ℂ) * h

theorem slot_of_later_entry {f : Family} {n : ℕ} {i j : Fin n} (hij : i < j) (hl : i.rev < j) :
    (j.rev,i.rev) ∈ classicalSlots f n := by
  rw [mem_classicalSlots]
  refine ⟨Fin.rev_lt_rev.mpr hij, Or.inl ?_⟩
  simpa only [Fin.rev_rev] using hl

theorem slot_bounds {f : Family} {n : ℕ} {i j : Fin n} (h : (i,j) ∈ classicalSlots f n)  :
    i < j ∧ j ≤ i.rev ∧ i < i.rev := by
  rw [mem_classicalSlots] at h
  rcases h with ⟨hij, h⟩
  rcases h with h | ⟨_, hj⟩
  · exact ⟨hij, le_of_lt h, lt_of_lt_of_le hij (le_of_lt h)⟩
  · have hle : j ≤ i.rev := le_of_eq hj
    exact ⟨hij, hle, lt_of_lt_of_le hij hle⟩

theorem slot_other_side {n : ℕ} {i j : Fin n} (hij : i < j) (hl : j ≤ i.rev) :
    i ≤ j.rev ∧ j.rev < i.rev := by
  have hiv : i.val < n := i.isLt
  have hjv : j.val < n := j.isLt
  have hijv : i.val < j.val := hij
  have hlv : j.val ≤ i.rev.val := hl
  rw [Fin.val_rev] at hlv
  constructor
  · change i.val ≤ j.rev.val
    rw [Fin.val_rev]
    omega
  · change j.rev.val < i.rev.val
    rw [Fin.val_rev, Fin.val_rev]
    omega

end BMSZ.Theory.Paper.JAMS.Family
