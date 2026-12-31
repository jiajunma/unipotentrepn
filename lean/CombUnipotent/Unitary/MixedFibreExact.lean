import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreMembership

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- The inverse images under the fixed-signature shortening are exactly the signed supports. -/
theorem mixed_exact
    (h : μ.colLens = glRaw ν.colLens bs)
    (π : SignFixed μ pq → {e : Signed ν // addPair e.val.sig bs.sum = pq})
    (hp : ∀ F, (π F).val.val = recover F.val.val bs)
    (F : SignFixed μ pq)
    (E : {e : Signed ν // addPair e.val.sig bs.sum = pq}) :
    F.val.val ∈ support E.val.val bs ↔ π F = E := by
  rw [mixed_membership h F E, ← hp F]
  constructor
  · intro he
    apply Subtype.ext
    apply Subtype.ext
    exact he
  · intro he
    exact congrArg (fun x ↦ x.val.val) he

end BMSZ.TypeA.Induction
