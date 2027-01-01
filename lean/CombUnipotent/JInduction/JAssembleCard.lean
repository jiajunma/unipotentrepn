import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Cardinality of the ambient group in the coefficient field. -/
theorem coset_group_cardinality [Fintype G] [Fintype H] [Fintype C] (e : C × H ≃ G) : (Fintype.card G : ℂ) = (Fintype.card C : ℂ) * (Fintype.card H : ℂ) := by
  rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]

end BMSZ.Counting.JInduction
