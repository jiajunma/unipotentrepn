import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Prod
import CombUnipotent.LeviExtension.InducedGradeProduct

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Real linear multiplication on the left and on the right. -/
def leviSandwich (d r : Matrix κ κ ℂ) : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ :=
  (LinearMap.mulRight ℝ r).comp (LinearMap.mulLeft ℝ d)

end BMSZ.Theory.LeviExtension
