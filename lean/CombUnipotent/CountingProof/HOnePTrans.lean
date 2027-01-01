import CombUnipotent.CountingProof.HOnePOrder
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Transitivity for three arbitrary simple representations. -/
theorem right_order_trans [Fintype W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]
    (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible]
    (Y : Representation ℂ W U) [Y.IsIrreducible] [FiniteDimensional ℂ Z]
    (T : Representation ℂ W Z) [T.IsIrreducible] (h : ConstituentOrder d X Y)
    (k : ConstituentOrder d Y T) : ConstituentOrder d X T := by
  rw [right_order_iff] at h k ⊢
  exact k.trans h

end BMSZ.Counting.Hecke
