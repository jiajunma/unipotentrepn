import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedShearModel
import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

/-- The two coordinate formulas intertwine the tangent with the diagonal action. -/
theorem levi_frame_levi (X Z : Submodule ℝ (Matrix κ κ ℂ)) (d s : Matrix κ κ ℂ) (hd : s * d = 1) (A : (X × Z) ≃ₗ[ℝ] (X × Z)) (ha : ∀ r : X × Z, (A r).1.val = leviSandwich d s r.1.val ∧ (A r).2.val = leviSandwich d s r.2.val) (r : X × Z) : radicalTangent X Z (A r) * d = d * radicalTangent X Z r := by
  change ((A r).1.val + (A r).2.val) * d = d * (r.1.val + r.2.val)
  rw [(ha r).1, (ha r).2]
  have h (Y : Matrix κ κ ℂ) : leviSandwich d s Y * d = d * Y := by
    change (d * Y * s) * d = d * Y
    calc
      (d * Y * s) * d = d * Y * (s * d) := mul_assoc (d * Y) s d
      _ = d * Y * 1 := by rw [hd]
      _ = d * Y := mul_one (d * Y)
  simp only [add_mul, h, mul_add]

end BMSZ.Theory.LeviExtension
