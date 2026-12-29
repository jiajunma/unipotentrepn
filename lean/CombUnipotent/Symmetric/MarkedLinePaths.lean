import CombUnipotent.Symmetric.MarkedSimpleAction
import CombUnipotent.Analysis.IntegralGradedDifferential

/-! # Real one-parameter subgroups in the weak differential model -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Analysis.SectionTen.Moment

variable {V G I : Type} [AddCommGroup V] [Module ℂ V] [Group G]

/-- The paths are actual one-parameter subgroups. No generating or
independence property of the collection of directions is needed here. -/
def OneParameterPaths [TopologicalSpace G] (P : Paths V G I) : Prop :=
  ∀ j, Continuous (P.line j) ∧ P.line j 0 = 1 ∧
    ∀ s t, P.line j (s + t) = P.line j s * P.line j t

/-- Real directions with arbitrary coefficients for the derived operators. -/
def alongRays {E : Type} [AddCommGroup E] [Module ℝ E]
    (e : E → G) (v : I → E) (c : Coordinate V → I → ℂ) : Paths V G I where
  line j t := e (t • v j)
  coeff := c

/-- Scalar rate before combining the directions. -/
def lineRate (P : Paths V G I) (χ : G →* ℂ) (j : I) : ℂ :=
  deriv (fun t ↦ χ (P.line j t)) 0

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
