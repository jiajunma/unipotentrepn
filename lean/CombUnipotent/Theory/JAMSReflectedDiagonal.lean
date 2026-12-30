import CombUnipotent.Theory.JAMSProjectedEntries
import Mathlib.Tactic.Abel

/-! # Commutators with an unprojected matrix unit -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem projected_diagonal_matrix {f : Family} {n : ℕ} (hc : classicalSize f n) (i : Fin n) :
    (projectedUnit hc i i).val = Matrix.single i i (1 : ℂ) - Matrix.single i.rev i.rev 1 := by
  rw [projected_unit_pair hc i i, gram_sign_sq hc i, one_smul]

theorem off_reflection_product {f : Family} {n : ℕ} (hc : classicalSize f n) {i j : Fin n} (h : j ≠
    i.rev) :
    (projectedUnit hc i j).val * Matrix.single j i 1 - Matrix.single j i 1 * (projectedUnit hc i
      j).val = Matrix.single i i 1 - Matrix.single j j 1 := by
  have h2 : i ≠ j.rev := by
    intro e
    apply h
    rw [e, Fin.rev_rev]
  rw [projected_unit_pair hc i j]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, matrix_unit_product]
  simp [h, h2, h.symm]

theorem reflected_diagonal_identity {n : ℕ} (k i j : Fin n) :
    (Matrix.single k k (1 : ℂ) - Matrix.single k.rev k.rev 1) * Matrix.single i j (1 : ℂ) -
      Matrix.single i j (1 : ℂ) * (Matrix.single k k (1 : ℂ) - Matrix.single k.rev k.rev 1) =
      projectedWeight k i j • Matrix.single i j (1 : ℂ) := by
  rw [sub_mul, mul_sub]
  have hregroup :
      Matrix.single k k (1 : ℂ) * Matrix.single i j (1 : ℂ) -
          Matrix.single k.rev k.rev (1 : ℂ) * Matrix.single i j (1 : ℂ) -
          (Matrix.single i j (1 : ℂ) * Matrix.single k k (1 : ℂ) -
            Matrix.single i j (1 : ℂ) * Matrix.single k.rev k.rev (1 : ℂ)) =
        (Matrix.single k k (1 : ℂ) * Matrix.single i j (1 : ℂ) -
          Matrix.single i j (1 : ℂ) * Matrix.single k k (1 : ℂ)) -
          (Matrix.single k.rev k.rev (1 : ℂ) * Matrix.single i j (1 : ℂ) -
            Matrix.single i j (1 : ℂ) * Matrix.single k.rev k.rev (1 : ℂ)) := by
    abel
  rw [hregroup, unit_diagonal_bracket k i j,
    unit_diagonal_bracket k.rev i j, ← sub_smul]
  have hw :
      projectedWeight k i j =
        ((if i = k then 1 else 0) - (if j = k then 1 else 0) : ℂ) -
          ((if i = k.rev then 1 else 0) - (if j = k.rev then 1 else 0) : ℂ) := by
    unfold projectedWeight slotProbe
    abel
  rw [hw]

theorem projected_coroot_positive {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    ∃ m : ℕ, 0 < m ∧ projectedIncrement i j = (m : ℂ) := by
  have hrev : i = j.rev ↔ j = i.rev := by
    constructor
    · intro e
      simpa using congrArg (fun x : Fin n => x.rev) e.symm
    · intro e
      simpa using congrArg (fun x : Fin n => x.rev) e.symm
  have hfix : i = i.rev → j = j.rev → False :=
    fun hi hj ↦ h (double_reverse_index hi hj)
  by_cases hA : i = i.rev
  · by_cases hB : j = j.rev
    · exact (hfix hA hB).elim
    · by_cases hD : j = i.rev
      · exact (h (hA.trans hD.symm)).elim
      · refine ⟨1, by decide, ?_⟩
        norm_num [projectedIncrement, projectedWeight, slotProbe,
          if_pos hA, if_neg hB, if_neg hD, if_neg h,
          if_neg (Ne.symm h), hrev]
  · by_cases hB : j = j.rev
    · by_cases hD : j = i.rev
      · have hD' : i = j.rev := hrev.mpr hD
        exact (h (hD'.trans hB.symm)).elim
      · refine ⟨1, by decide, ?_⟩
        norm_num [projectedIncrement, projectedWeight, slotProbe,
          if_neg hA, if_pos hB, if_neg hD, if_neg h,
          if_neg (Ne.symm h), hrev]
    · by_cases hD : j = i.rev
      · refine ⟨4, by decide, ?_⟩
        norm_num [projectedIncrement, projectedWeight, slotProbe,
          if_neg hA, if_neg hB, if_pos hD, if_neg h,
          if_neg (Ne.symm h), hrev]
      · refine ⟨2, by decide, ?_⟩
        norm_num [projectedIncrement, projectedWeight, slotProbe,
          if_neg hA, if_neg hB, if_neg hD, if_neg h,
          if_neg (Ne.symm h), hrev]

theorem opposite_factor_symmetric (f : Family) {n : ℕ} (i j : Fin n) :
    oppositeFactor f j i = oppositeFactor f i j := by
  have h : i = j.rev ↔ j = i.rev := by
    constructor
    · intro e
      rw [e, Fin.rev_rev]
    · intro e
      rw [e, Fin.rev_rev]
  simp only [oppositeFactor, h]

theorem projected_antidiagonal {f : Family} {n : ℕ} (hc : classicalSize f n) (i : Fin n) :
    (projectedUnit hc i i.rev).val = oppositeFactor f i i.rev • Matrix.single i i.rev (1 : ℂ) := by
  rw [projected_unit_pair hc i i.rev, Fin.rev_rev, gram_sign_pair hc i]
  unfold oppositeFactor
  rw [if_pos rfl, sub_smul, one_smul]

end BMSZ.Theory.Paper.JAMS.Family
