import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- The shifted painting parameter set is finite. -/
theorem mixed_finite : Finite (Shifted ν bs.sum pq) := by
  exact Finite.of_injective (shiftedSigns ν bs.sum pq) (shiftedSigns ν bs.sum pq).injective

end BMSZ.TypeA.Induction
