import CombUnipotent.CountingProof.HOnePOrder
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Reflexivity on any simple. -/
theorem right_order_refl [Fintype W] [FiniteDimensional ℂ V]
    (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] :
    ConstituentOrder d X X := by
  exact (right_order_iff d X X).mpr le_rfl

end BMSZ.Counting.Hecke
