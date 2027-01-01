import CombUnipotent.JInduction.JRowRestrict
import CombUnipotent.JInduction.JRowSupported
import CombUnipotent.JInduction.JRowAction
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Both support and ambient action from the actual ambient identity. -/
theorem row_lift_supported_ambient [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (hi : Function.Injective i) (c : MonoidAlgebra ℂ G) (m : V →ₗ[ℂ] ℂ) (v : Z) (w : Z) (hv : v ≠ 0) (hm : ∀ z : V, P.asAlgebraHom c z = m z • i v) : rowLift S (m.comp i.toLinearMap) w ∈ leftColumnSpan c ∧ ∀ z : V, P.asAlgebraHom (rowLift S (m.comp i.toLinearMap) w) z = m z • i w := by
  have hc : S.asAlgebraHom c = (m.comp i.toLinearMap).smulRight v :=
    column_restrict_rank_one S P i hi c m v hm
  constructor
  · exact row_lift_mem_left_span S c (m.comp i.toLinearMap) v w hv hc
  · intro z
    exact row_lift_ambient S hS P i c (m.comp i.toLinearMap) m v w hv hc hm z

end BMSZ.Counting.JInduction
