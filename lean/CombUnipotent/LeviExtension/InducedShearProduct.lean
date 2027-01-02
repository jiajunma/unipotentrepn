import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedCoverMatrixPoint
import CombUnipotent.LeviExtension.InducedShearModel
import CombUnipotent.LeviExtension.InducedCoverModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

/-- The lifted chart factors the original projected matrix in its two real grades. -/
theorem levi_frame_product [TopologicalSpace H] (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ z : Z, radicalGrade l 2 z.val) (ρ : H →* (Matrix κ κ ℂ)) (L P : Subgroup H) (q : L × (X × Z) ≃ₜ P) (k : ℕ) (hk : 0 < k) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (hq : ∀ y : L × (X × Z), (q y).val = y.1.val * radicalPower w k y.2) (p : P) : ρ p.val = (ρ (q.symm p).1.val) * radicalChart X Z (q.symm p).2 := by
  have h := hq (q.symm p)
  rw [q.apply_symm_apply] at h
  calc
    ρ p.val = ρ ((q.symm p).1.val * radicalPower w k (q.symm p).2) := congrArg ρ h
    _ = ρ (q.symm p).1.val * ρ (radicalPower w k (q.symm p).2) := map_mul ρ _ _
    _ = ρ (q.symm p).1.val * radicalChart X Z (q.symm p).2 := by
      rw [radical_power_chart_project l hl X Z hp hx hz ρ k hk w hw (q.symm p).2]

end BMSZ.Theory.LeviExtension
