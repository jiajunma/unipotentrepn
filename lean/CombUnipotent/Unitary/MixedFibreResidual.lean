import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreErase
import CombUnipotent.Unitary.MixedFibreSignature

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- The recovered signed diagram belongs to the shifted signature set. -/
theorem mixed_residual (h : μ.colLens = glRaw ν.colLens bs) (F : SignFixed μ pq) : ∃ E : {e : Signed ν // addPair e.val.sig bs.sum = pq}, E.val.val = recover F.val.val bs := by
  exact ⟨⟨⟨recover F.val.val bs, (mixed_erase h F).2⟩, mixed_signature h F⟩, rfl⟩

end BMSZ.TypeA.Induction
