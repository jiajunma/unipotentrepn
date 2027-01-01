import CombUnipotent.JInduction.JSupportSingle
import CombUnipotent.JInduction.JSupportModel
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Every element of the sum kills every vector in the common kernel. -/
theorem joined_columns_annihilate (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) (z : Z) (hz : ∀ j, S.asAlgebraHom (c j) z = 0) (y : MonoidAlgebra ℂ G) (hy : y ∈ (⨆ j : ι, leftColumnSpan (c j))) : S.asAlgebraHom y z = 0 := by
  classical
  refine Submodule.iSup_induction (motive := fun t : MonoidAlgebra ℂ G => S.asAlgebraHom t z = 0)
    (fun i => leftColumnSpan (c i)) hy ?_ ?_ ?_
  · intro i x hx
    exact principal_column_annihilates S (c i) z (hz i) x hx
  · simp only [map_zero, LinearMap.zero_apply]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, hx, hy, add_zero]

end BMSZ.Counting.JInduction
