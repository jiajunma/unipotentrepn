import CombUnipotent.Theory.JAMSCharacter
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Group.Units

/-! # The real group exponential used in the two linear rows -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real exponential in a complete normed real algebra, with its inverse.
It applies to both real and quaternionic matrix algebras. -/
def realUnitExp {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (x : R) : Rˣ :=
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  letI := NormedSpace.invertibleExp x
  unitOfInvertible (NormedSpace.exp x)

end BMSZ.Theory.Paper.JAMS.Family
