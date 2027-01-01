import CombUnipotent.JInduction.JSupportZero
import CombUnipotent.JInduction.JSupportFactor
import CombUnipotent.JInduction.JSupportComponents
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Factor an endomorphism through the actions of the specified list. -/
theorem column_action_factor_sum [Fintype ι] (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) (B : Module.End ℂ Z) (hk : ∀ z : Z, (∀ j, S.asAlgebraHom (c j) z = 0) → B z = 0) : ∃ A : ι → Module.End ℂ Z, B = (∑ j : ι, (A j).comp (S.asAlgebraHom (c j))) := by
  classical
  have hk' : ∀ z : Z, columnSamples S c z = 0 → B z = 0 := by
    intro z hz
    exact hk z ((column_samples_zero S c z).mp hz)
  obtain ⟨F, hF⟩ := column_kernel_factor (columnSamples S c) B hk'
  obtain ⟨A, hA⟩ := column_sample_components S c F
  exact ⟨A, hF.symm.trans hA⟩

end BMSZ.Counting.JInduction
