import CombUnipotent.LeviExtension.InducedGradeModel
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace BMSZ.Theory.LeviExtension

open scoped Matrix Classical

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Reflection of the central coordinate around the prescribed half shift. -/
def radicalReflection (T : E →ₗ[ℝ] W) : Module.End ℝ (E × W) :=
  (LinearMap.fst ℝ E W).prod
    (T.comp (LinearMap.fst ℝ E W) - LinearMap.snd ℝ E W)

/-- Add the indicated central shift, leaving the degree one coordinate fixed. -/
def radicalShear (T : E →ₗ[ℝ] W) : Module.End ℝ (E × W) :=
  (radicalReflection T).comp (radicalReflection (0 : E →ₗ[ℝ] W))

/-- The full bracket in the central subspace, twice the given half correction. -/
def radicalFullBracket (X Z : Submodule ℝ (Matrix κ κ ℂ))
    (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (x : X) : X →ₗ[ℝ] Z :=
  (2 : ℝ) • (((2 : ℝ)⁻¹ •
    ((LinearMap.mulLeft ℝ x.val - LinearMap.mulRight ℝ x.val).comp X.subtype)).codRestrict Z (hp x))

/-- Add the grade one and central coordinates in the defining matrix space. -/
def radicalTangent (X Z : Submodule ℝ (Matrix κ κ ℂ)) :
    X × Z →ₗ[ℝ] Matrix κ κ ℂ :=
  X.subtype.comp (LinearMap.fst ℝ X Z) + Z.subtype.comp (LinearMap.snd ℝ X Z)

/-- A real trace coordinate on the ambient matrices. -/
def radicalCoordinate (N : Matrix κ κ ℂ) : Matrix κ κ ℂ →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp
    ((Matrix.traceLinearMap κ ℝ ℂ).comp (LinearMap.mulLeft ℝ Nᴴ))

end BMSZ.Theory.LeviExtension
