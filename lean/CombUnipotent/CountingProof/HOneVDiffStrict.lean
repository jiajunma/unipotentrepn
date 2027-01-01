import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVSub
import CombUnipotent.CountingProof.HOneVZero

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The difference of two columns has only strict powers. -/
theorem column_sub_strict {y : W} {f g : Regular W} (hf : IsColumn cs y f) (hg : IsColumn cs y g) (z : W) : StrictPowers ((f - g) z) := by
  rw [Finsupp.sub_apply]
  by_cases h : z = y
  · subst z
    rw [hf.2.1, hg.2.1, sub_self]
    exact strictPowers_zero
  · exact strictPowers_sub (hf.2.2.2 z h) (hg.2.2.2 z h)

end BMSZ.Counting.Hecke
