import CombUnipotent.Theory.JAMSSplitPaths
import CombUnipotent.Theory.JAMSEliminationTwo
import CombUnipotent.Theory.JAMSEliminationTwoProofs
import CombUnipotent.Theory.JAMSEliminationTwoIdentities

/-! # Generating the real determinant one group with rotations and lower shears -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Matrix
open scoped Real

def generated : Subgroup (RealGL 2) :=
  Subgroup.closure (Set.range rotGL ∪ Set.range lowGL)

theorem rot_mem (t : ℝ) : rotGL t ∈ generated :=
  Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)

theorem low_mem (t : ℝ) : lowGL t ∈ generated :=
  Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)

theorem quarter_inverse :
    ((rotGL (π / 2))⁻¹).val = !![0, -1; 1, 0] := by
  rw [inverse_direction rot_direction, rot_val]
  simp

theorem up_mem (t : ℝ) : upGL t ∈ generated := by
  have he : rotGL (π / 2) * lowGL (-t) * (rotGL (π / 2))⁻¹ = upGL t := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, quarter_inverse, rot_val, rotation_quarter,
      low_val, up_val, upper_rotation_word]
  rw [← he]
  exact generated.mul_mem (generated.mul_mem (rot_mem _) (low_mem _))
    (generated.inv_mem (rot_mem _))

theorem diagonal_mem (a : ℝ) (ha : a ≠ 0) :
    ∃ g ∈ generated, g.val = !![a, 0; 0, a⁻¹] := by
  refine ⟨upGL a * lowGL (-a⁻¹) * upGL a * (rotGL (π / 2))⁻¹,
    generated.mul_mem (generated.mul_mem (generated.mul_mem (up_mem _) (low_mem _))
      (up_mem _)) (generated.inv_mem (rot_mem _)), ?_⟩
  simp only [Units.val_mul, up_val, low_val, quarter_inverse]
  exact diagonal_rotation_word a ha

theorem pivot_mem (g : RealGL 2) (hd : g.val.det = 1) (ha : g.val 0 0 ≠ 0) :
    g ∈ generated := by
  obtain ⟨D, hD, he⟩ := diagonal_mem _ ha
  have h : lowGL (g.val 1 0 / g.val 0 0) * D * upGL (g.val 0 1 / g.val 0 0) = g := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, low_val, up_val, he]
    rw [Matrix.det_fin_two] at hd
    exact (pivot_decomposition _ _ _ _ ha hd).trans (Matrix.eta_fin_two g.val).symm
  rw [← h]
  exact generated.mul_mem (generated.mul_mem (low_mem _) hD) (up_mem _)

/-- No restriction on the signs of the pivots is needed. -/
theorem determinant_one_mem (g : RealGL 2) (hd : g.val.det = 1) : g ∈ generated := by
  by_cases hp : g.val 0 0 = 0
  · have h : rotGL (π / 2) * g ∈ generated := by
      apply pivot_mem
      · rw [Units.val_mul, det_mul, rot_val, rotation_det, hd, one_mul]
      · rw [Units.val_mul, rot_val, rotation_quarter]
        exact nonzero_second_pivot g.val hd hp
    simpa only [inv_mul_cancel_left] using
      generated.mul_mem (generated.inv_mem (rot_mem (π / 2))) h
  · exact pivot_mem g hd hp

end BMSZ.Theory.Paper.JAMS.RankTwo
