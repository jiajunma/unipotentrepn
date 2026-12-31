import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreResidual

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- The shortening equation defines a function on fixed diagrams. -/
theorem mixed_recovered (h : μ.colLens = glRaw ν.colLens bs) (pq : Signs) :
    ∃ π : SignFixed μ pq → {e : Signed ν // addPair e.val.sig bs.sum = pq},
      ∀ F, (π F).val.val = recover F.val.val bs := by
  classical
  exact ⟨fun F => Classical.choose (mixed_residual (pq := pq) h F),
    fun F => Classical.choose_spec (mixed_residual (pq := pq) h F)⟩

end BMSZ.TypeA.Induction
