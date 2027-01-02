import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {G : Type} [Group G]

/-- The coefficient at an included subgroup point is unchanged. -/
theorem integral_range_coeff (K : Subgroup G) (a : MonoidAlgebra ℂ K) (h : K) :
    (MonoidAlgebra.mapDomainAlgHom ℂ ℂ K.subtype a).coeff h.val = a.coeff h := by
  change Finsupp.mapDomain (fun t : K => t.val) a.coeff h.val = a.coeff h
  apply Finsupp.mapDomain_apply_of_injective Subtype.val_injective

end BMSZ.Counting.JInduction
