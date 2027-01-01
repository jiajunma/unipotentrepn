import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOnePRecover
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- The fibre over the span is the whole set of right labels on the component. -/
theorem labelSpan_eq_iff [Fintype W] [Fintype L] (d : Basis W ℂ (W → ℂ)) (S : Resolution W L) (i : W) (a : L) : labelSpan d S a = principalSpan d i ↔ cellMultiplicity d i (S.action a) ≠ 0 := by
  letI : (S.action a).IsIrreducible := S.simple a
  exact rightSpan_eq_iff d (S.action a) i

end BMSZ.Counting.Hecke
