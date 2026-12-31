import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreColumns

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- Shortening a target leaves the prescribed residual diagram and recovers its own fibre. -/
theorem mixed_erase (h : μ.colLens = glRaw ν.colLens bs) (F : SignFixed μ pq) : F.val.val ∈ support (recover F.val.val bs) bs ∧ (recover F.val.val bs).cols = ν.colLens := by
  exact BMSZ.TypeA.Induction.inverse ν.colLens_sorted (mixed_columns h F)

end BMSZ.TypeA.Induction
