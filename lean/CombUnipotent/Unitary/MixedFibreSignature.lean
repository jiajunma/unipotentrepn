import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreErase

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- The shortening exactly removes the signature shift. -/
theorem mixed_signature (h : μ.colLens = glRaw ν.colLens bs) (F : SignFixed μ pq) : addPair (recover F.val.val bs).sig bs.sum = pq := by
  exact (support_signature (mixed_erase h F).1).symm.trans F.property

end BMSZ.TypeA.Induction
