import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Simultaneous action evaluated in one coordinate. -/
theorem column_samples_apply (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) (z : Z) (j : ι) : columnSamples S c z j = S.asAlgebraHom (c j) z := by
  rfl

end BMSZ.Counting.JInduction
