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

/-- The parent satisfying the support condition is unique. -/
theorem mixed_unique (F : SignFixed μ pq)
    (E D : {e : Signed ν // addPair e.val.sig bs.sum = pq})
    (he : F.val.val ∈ support E.val.val bs)
    (hd : F.val.val ∈ support D.val.val bs) : E = D := by
  apply Subtype.ext
  apply Subtype.ext
  exact (erase_all he).symm.trans (erase_all hd)

end BMSZ.TypeA.Induction
