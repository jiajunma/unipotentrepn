import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreResidual
import CombUnipotent.Unitary.MixedFibreMembership
import CombUnipotent.Unitary.MixedFibreUnique

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- Every signed target has precisely one shifted parent. -/
theorem mixed_exists_unique (h : μ.colLens = glRaw ν.colLens bs) (F : SignFixed μ pq) : ∃! E : {e : Signed ν // addPair e.val.sig bs.sum = pq}, F.val.val ∈ support E.val.val bs := by
  obtain ⟨E, hE⟩ := mixed_residual h F
  have hEsupp : F.val.val ∈ support E.val.val bs :=
    (mixed_membership h F E).2 hE.symm
  refine ⟨E, hEsupp, ?_⟩
  intro D hD
  exact (mixed_unique F E D hEsupp hD).symm

end BMSZ.TypeA.Induction
