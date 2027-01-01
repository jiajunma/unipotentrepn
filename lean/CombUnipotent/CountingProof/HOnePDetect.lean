import CombUnipotent.CountingProof.HOneUGenerator
import CombUnipotent.CountingProof.HOneUDetect
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Inclusion of spans forces a path. -/
theorem principalSpan_reach [Fintype W] (d : Basis W ℂ (W → ℂ)) (i j : W) (h : principalSpan d j ≤ principalSpan d i) : Wall.reach (doubleAction W) d i j := by
  apply principalSpan_detect d i j (d j) (h (principalSpan_self d j))
  rw [Basis.repr_self, Finsupp.single_eq_same]
  exact one_ne_zero

end BMSZ.Counting.Hecke
