import CombUnipotent.Annihilator.OrbitCharacters
import CombUnipotent.Annihilator.OrbitSeparation
import CombUnipotent.Annihilator.FiniteRepresentatives
import CombUnipotent.Annihilator.FullWeights

/-! # Reduction of the centre theorem to finite highest weight modules -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


/-- The orbit form of the centre theorem, in Verma normalization. -/
theorem centre_theorem : CentreTheorem R :=
  R.centre_of_characters (finiteFactors R.fullWeights.root).orbit_characters

theorem centre_orbits : CentreOrbits R := R.centre_theorem.2

end Flag.Roots
end BMSZ.Counting.Continuation.AV
