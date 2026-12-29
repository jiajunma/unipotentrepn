import CombUnipotent.Theory.JAMSCayleyForms
import CombUnipotent.Theory.JAMSCayleyDiagonal
import CombUnipotent.Theory.JAMSCayleyDiagonalProofs
import CombUnipotent.Theory.JAMSCayleyDiagonalIdentities

/-! # The determinant one image and its exponential growth estimate -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Matrix

theorem generated_determinant {g : RealGL 2} (hg : g ∈ generated) :
    g.val.det = 1 := by
  have hs : generated ≤ (GeneralLinearGroup.det : RealGL 2 →* ℝˣ).ker := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    change GeneralLinearGroup.det x = 1
    apply Units.ext
    change x.val.det = 1
    rcases hx with (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · rw [rot_val, rotation_det]
    · rw [low_val, lower_determinant_real]
  have he : GeneralLinearGroup.det g = 1 := hs hg
  exact congrArg Units.val he

theorem torus_mem (t : ℝ) : torusGL t ∈ generated := by
  apply determinant_one_mem
  rw [torus_val, diagonal_determinant_real]

theorem cayley_continuous : Continuous cayley := by
  exact (coordinate_continuity cayleyBasis cayleyInverse).comp
    (real_cast_continuity.comp Units.continuous_val)

/-- The complete determinant one isometry group comes from real
rotations and lower shears. No topological closure is used. -/
theorem cayley_surjective {g : Mat 2} (hd : g.det = 1)
    (hu : gᴴ * splitMetric * g = splitMetric) :
    ∃ x : ↥generated, cayley x.val = g := by
  let y := cayleyInverse * g * cayleyBasis
  let a := Matrix.of (fun i j ↦ (y i j).re)
  obtain ⟨h₁, h₂⟩ := real_coordinates hd hu
  have ha : a.det = 1 := recovered_determinant y h₁ h₂
  obtain ⟨x, hx⟩ := real_determinant_one_lift a ha
  have hm : realMatrix x = y := by
    rw [realMatrix, hx]
    exact h₂
  refine ⟨⟨x, determinant_one_mem x (by rw [hx, ha])⟩, ?_⟩
  change cayleyBasis * realMatrix x * cayleyInverse = g
  rw [hm]
  exact coordinate_recovery cayley_right_inverse g

theorem cayley_torus (t : ℝ) :
    cayley (torusGL t) =
      !![(((Real.exp t + Real.exp (-t)) / 2 : ℝ) : ℂ),
          (((Real.exp t - Real.exp (-t)) / 2 : ℝ) : ℂ);
          (((Real.exp t - Real.exp (-t)) / 2 : ℝ) : ℂ),
          (((Real.exp t + Real.exp (-t)) / 2 : ℝ) : ℂ)] := by
  rw [cayley, realMatrix, torus_val, real_diagonal_cast]
  exact cayley_diagonal _ _

theorem cayley_height (t : ℝ) (ht : 0 ≤ t) :
    height cayley (torusGL t) ≤ 5 * Real.exp t := by
  have h₁ : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
  have h₂ : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  simp only [height, inverse_direction torus_direction, cayley_torus, neg_neg]
  exact cayley_entry_height h₁ (Real.exp_pos _).le h₂

end BMSZ.Theory.Paper.JAMS.RankTwo
