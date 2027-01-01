import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- The sum of the individual insertions is the original tuple. -/
theorem column_reconstruct_pi [Fintype ι] [DecidableEq ι] (x : ι → Z) :
    (∑ j : ι, LinearMap.single ℂ (fun _ : ι => Z) j (x j)) = x := by
  simpa only [LinearMap.single_apply] using LinearMap.sum_single_apply (fun _ : ι => Z) x

end BMSZ.Counting.JInduction
