import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Every simple generator increases length at the unit. -/
theorem simple_raises_one (cs : CoxeterSystem M W) (i : B) :
    cs.length (1 : W) < cs.length (cs.simple i * 1) := by
  have h := cs.length_simple_mul (1 : W) i
  rw [cs.length_one] at h ⊢
  omega

end BMSZ.Counting.Hecke
