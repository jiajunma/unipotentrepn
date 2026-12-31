import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreSource

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- Every shifted diagram has at least one signed target extension. -/
theorem mixed_lift (h : μ.colLens = glRaw ν.colLens bs)
    (E : {e : Signed ν // addPair e.val.sig bs.sum = pq}) :
    ∃ F : SignFixed μ pq, F.val.val ∈ support E.val.val bs := by
  obtain ⟨G, hg⟩ := supported E.val.val bs
  obtain ⟨hc, hs⟩ := mixed_source h E G hg
  exact ⟨⟨⟨G, hc⟩, hs⟩, hg⟩

end BMSZ.TypeA.Induction
