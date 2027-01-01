import CombUnipotent.JInduction.JAssembleCard
import CombUnipotent.JInduction.JAssembleScalar
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Combine the scale of the section with the subgroup lift factor. -/
theorem coset_group_normalization [Fintype G] [Fintype H] [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] (e : C × H ≃ G) (hu : 0 < finrank ℂ U) :
    (finrank ℂ U : ℂ) / (Fintype.card H : ℂ) * ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) =
      (finrank ℂ Z : ℂ) / (Fintype.card G : ℂ) := by
  rw [coset_group_cardinality e]
  apply coset_normalization_product
  · exact block_card_ne_zero e
  · exact subgroup_order_ne_zero H
  · exact_mod_cast hu.ne'

end BMSZ.Counting.JInduction
