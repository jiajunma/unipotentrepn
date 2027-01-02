import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedShearCoordinate
import CombUnipotent.LeviExtension.InducedShearAction
import CombUnipotent.LeviExtension.InducedShearDet
import CombUnipotent.LeviExtension.InducedShearModel
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedImageModel
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

/-- The full real frame determinant has the same absolute value as the diagonal action. -/
theorem levi_frame_absolute (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ z : Z, radicalGrade l 2 z.val) (d s : Matrix κ κ ℂ) (hd : s * d = 1) (A : (X × Z) ≃ₗ[ℝ] (X × Z)) (ha : ∀ r : X × Z, (A r).1.val = leviSandwich d s r.1.val ∧ (A r).2.val = leviSandwich d s r.2.val) (a : X × Z) (J : Matrix κ κ ℂ) (hJ : d * radicalChart X Z a * J = 1) (b : Module.Basis ι ℝ (X × Z)) (N : ι → Matrix κ κ ℂ) (hn : ∀ i, N i = radicalTangent X Z (b i)) (ho : ∀ i j, realFrameEntry (N i) (N j) = if i = j then 1 else 0) : |(Matrix.of fun i j => realFrameEntry (N i) ((d * radicalChart X Z a) * N j * J)).det| = |LinearMap.det A.toLinearMap| := by
  transitivity |LinearMap.det (A.toLinearMap.comp (radicalShear (radicalFullBracket X Z hp a.1)))|
  · rw [← LinearMap.det_toMatrix b]
    apply congrArg abs
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    rw [Matrix.of_apply, LinearMap.toMatrix_apply, hn j,
      levi_frame_action l hl X Z hp hx hz d s hd A ha a J hJ (b j)]
    have hcoord := LinearMap.congr_fun
      (levi_frame_coordinate X Z b N hn ho i)
      ((A.toLinearMap.comp (radicalShear (radicalFullBracket X Z hp a.1))) (b j))
    exact hcoord
  · exact levi_frame_det (radicalFullBracket X Z hp a.1) A

end BMSZ.Theory.LeviExtension
