import CombUnipotent.JInduction.JSupportApply
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- The sample kernel is the common kernel of the actions. -/
theorem column_samples_zero (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) (z : Z) : columnSamples S c z = 0 ↔ ∀ j, S.asAlgebraHom (c j) z = 0 := by
  constructor
  · intro h j
    have hj := congrFun h j
    rw [column_samples_apply] at hj
    exact hj
  · intro h
    funext j
    rw [column_samples_apply]
    exact h j

end BMSZ.Counting.JInduction
