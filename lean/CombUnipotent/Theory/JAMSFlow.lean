import CombUnipotent.Theory.JAMSAutomorphisms
import CombUnipotent.Theory.JAMSExponential

/-! # Exponential conjugation on the enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Analytic
open scoped Matrix.Norms.Operator

variable {f : Family} {n : ℕ}

/-- The complex exponential line in the full group. -/
def expPath (x : f.Lie n) (t : ℂ) : f.fullGroup n :=
  ⟨unitExp (t • x.val), exp_preserves_gram (t • x)⟩

/-- The orbit through an element of the enveloping algebra. -/
def curve (x : f.Lie n) (u : f.U n) (t : ℂ) : f.U n :=
  f.fullAction n (expPath x t) u

end BMSZ.Theory.Paper.JAMS.Family
