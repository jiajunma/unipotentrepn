import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.Basic

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The contribution of a translate to the compact projection test. -/
def compactTestTerm (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ)
    (v : V) (g : G) : ℝ :=
  H g ^ (-a) * ‖P (U g v)‖

/-- The weighted projection test at the start of (UF3). -/
def compactTestNorm (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ)
    (v : V) : ℝ :=
  ⨆ g : G, compactTestTerm U P H a v g

/-- Common kernel of the translated compact test operators. -/
def compactTestKernel (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) : Submodule ℂ V :=
  ⨅ g : G, LinearMap.ker (P.comp (U g).toLinearIsometry.toContinuousLinearMap).toLinearMap

end BMSZ.Theory.Paper.JAMS
