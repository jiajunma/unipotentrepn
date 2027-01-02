import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedShearModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

/-- Doubling the half correction gives the actual matrix commutator. -/
theorem levi_frame_bracket (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (x y : X) : (radicalFullBracket X Z hp x y).val = x.val * y.val - y.val * x.val := by
  change (2 : ℝ) • ((2 : ℝ)⁻¹ • (x.val * y.val - y.val * x.val)) = _
  rw [smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]

end BMSZ.Theory.LeviExtension
