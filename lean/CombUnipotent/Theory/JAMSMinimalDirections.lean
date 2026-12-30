import CombUnipotent.Theory.JAMSSignedBlock
import CombUnipotent.Theory.JAMSDecayWeight
import CombUnipotent.Theory.JAMSMassLine
import CombUnipotent.Theory.JAMSCovarianceEntries

/-! # Opposite entries in the two signed blocks -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Orbit UnitaryFock UnitaryFock.Covariant
open scoped ComplexConjugate

/-- Write the velocity in the original signature coordinates. For opposite
signs the choices one and i give the two real measured directions. -/
def mixedVelocity (cv : Bool) (z : Signs) (i j : Fin (z.1 + z.2)) (u : ℂ) :
    Signature.Sq (cv,z) :=
  let e : Signature.Axis (cv,z) ≃ Fin (z.1 + z.2) := finSumFinEquiv
  u • Matrix.single (e.symm i) (e.symm j) 1 +
    conj u • Matrix.single (e.symm j) (e.symm i) 1

end BMSZ.Theory.Paper.JAMS
