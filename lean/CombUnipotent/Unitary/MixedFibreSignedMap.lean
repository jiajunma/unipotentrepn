import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreRecovered
import CombUnipotent.Unitary.MixedFibreOnto
import CombUnipotent.Unitary.MixedFibreExact

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- The signed supports partition the prescribed target signature into nonempty fibres. -/
theorem mixed_signed_map (h : μ.colLens = glRaw ν.colLens bs) (pq : Signs) :
    ∃ π : SignFixed μ pq → {e : Signed ν // addPair e.val.sig bs.sum = pq}, Function.Surjective π ∧ ∀ F E, F.val.val ∈ support E.val.val bs ↔ π F = E := by
  obtain ⟨π, hp⟩ := mixed_recovered h pq
  exact ⟨π, mixed_onto h π hp, fun F E => mixed_exact h π hp F E⟩

end BMSZ.TypeA.Induction
