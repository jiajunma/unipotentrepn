import CombUnipotent.Theory.JAMSUnitaryRealForm
import CombUnipotent.Theory.JAMSPacket

/-! # Unitary columns with both indices in the original signature order -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition

/-- Reindex both blocks by the same equivalence as the unitary matrix
in the packet definition. The sign of the cover remains part of the source. -/
def unitaryColumns (cv : Bool) (s : BMSZ.Orbit.Signs) :
    Sq (cv,s) →ₗ[ℝ] Mat (s.1 + s.2) :=
  (Matrix.reindexLinearEquiv ℂ ℂ finSumFinEquiv finSumFinEquiv).toLinearMap.restrictScalars ℝ

end BMSZ.Theory.Paper.JAMS.Family
