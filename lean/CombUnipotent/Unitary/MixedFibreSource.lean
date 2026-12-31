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

/-- An extension of any shifted diagram has the prescribed columns and signature. -/
theorem mixed_source (h : μ.colLens = glRaw ν.colLens bs) (E : {e : Signed ν // addPair e.val.sig bs.sum = pq}) (G : SYD) (hg : G ∈ support E.val.val bs) : G.cols = μ.colLens ∧ G.sig = pq := by
  constructor
  · rw [support_columns hg, E.val.property]
    exact h.symm
  · exact (support_signature hg).trans E.property

end BMSZ.TypeA.Induction
