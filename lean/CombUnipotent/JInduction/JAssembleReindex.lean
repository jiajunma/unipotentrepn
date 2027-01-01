import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A sum over all group elements in the given coset coordinates. -/
theorem coset_group_sum [Fintype G] [Fintype C] [Fintype H] (e : C × H ≃ G) (w : G → MonoidAlgebra ℂ G) : (∑ c : C, ∑ h : H, w (e (c,h))) = ∑ g : G, w g := by
  simpa only [Fintype.sum_prod_type] using e.sum_comp w

end BMSZ.Counting.JInduction
