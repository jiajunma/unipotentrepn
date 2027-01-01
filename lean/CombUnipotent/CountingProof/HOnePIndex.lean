import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOnePOrder
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Order on resolution labels is reverse inclusion of spans. -/
theorem labelSpan_le_iff [Fintype W] [Fintype L] (d : Basis W ℂ (W → ℂ)) (S : Resolution W L) (a b : L) :
    labelSpan d S b ≤ labelSpan d S a ↔ ConstituentOrder d (S.action a) (S.action b) := by
  letI : (S.action a).IsIrreducible := S.simple a
  letI : (S.action b).IsIrreducible := S.simple b
  unfold labelSpan
  exact (right_order_iff d (S.action a) (S.action b)).symm

end BMSZ.Counting.Hecke
