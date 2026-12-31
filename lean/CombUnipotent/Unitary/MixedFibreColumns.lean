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

/-- A target diagram has the full mixed column list. -/
theorem mixed_columns (h : μ.colLens = glRaw ν.colLens bs) (F : SignFixed μ pq) :
    F.val.val.cols = glRaw ν.colLens bs := by
  exact F.val.property.trans h

end BMSZ.TypeA.Induction
