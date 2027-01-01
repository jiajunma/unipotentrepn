import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Restrict the ambient rank-one action on the chosen subrepresentation. -/
theorem column_restrict_rank_one
    (S : Representation ℂ G Z) (P : Representation ℂ G V)
    (i : S.IntertwiningMap P) (hi : Function.Injective i)
    (c : MonoidAlgebra ℂ G) (m : V →ₗ[ℂ] ℂ) (v : Z)
    (hm : ∀ z : V, P.asAlgebraHom c z = m z • i v) :
    S.asAlgebraHom c = (m.comp i.toLinearMap).smulRight v := by
  apply LinearMap.ext
  intro w
  apply hi
  have hF := (Representation.IntertwiningMap.equivLinearMapAsModule S P i).map_smul
    c (S.asModuleEquiv.symm w)
  change i (S.asAlgebraHom c w) = P.asAlgebraHom c (i w) at hF
  rw [hF, hm (i w), LinearMap.smulRight_apply, LinearMap.comp_apply]
  exact (i.toLinearMap.map_smul (m (i w)) v).symm

end BMSZ.Counting.JInduction
