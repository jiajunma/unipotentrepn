import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.Theory.InducedUnitaryHaar

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Classical Topology Matrix Matrix.Norms.Elementwise
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {H J : Type} [Group H] [Group J]

/-- The conjugate transpose of a real matrix curve has the transposed conjugate derivative. -/
theorem levi_forward_star (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (hF : ∀ i j : κ, HasDerivAt (fun t : ℝ => F t i j) (U i j) 0) : ∀ i j : κ, HasDerivAt (fun t : ℝ => (F t)ᴴ i j) (Uᴴ i j) 0 := by
  intro i j
  exact (hF j i).star

end BMSZ.Theory.LeviExtension
