import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Ordered action with the first letter acting on the result for the tail. -/
def frequencyWord (D : ι → V →ₗ[ℂ] V) (a : List ι) (x : V) : V :=
  a.foldr (fun i y => D i y) x

/-- Scalar product of the real frequencies with repetitions along a word. -/
def frequencySymbol (ξ : ι → ℝ) (a : List ι) : ℂ :=
  (a.map (fun i => (ξ i : ℂ))).prod

end BMSZ.Theory.Paper.JAMS
