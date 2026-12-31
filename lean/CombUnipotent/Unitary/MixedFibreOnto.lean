import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreLift
import CombUnipotent.Unitary.MixedFibreExact

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- The fixed-signature shortening hits every shifted parent. -/
theorem mixed_onto
    (h : μ.colLens = glRaw ν.colLens bs)
    (π : SignFixed μ pq → {e : Signed ν // addPair e.val.sig bs.sum = pq})
    (hp : ∀ F, (π F).val.val = recover F.val.val bs) :
    Function.Surjective π := by
  intro E
  obtain ⟨F, hF⟩ := mixed_lift h E
  exact ⟨F, (mixed_exact h π hp F E).mp hF⟩

end BMSZ.TypeA.Induction
