import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {G : Type} [Group G]

/-- The subgroup image consists exactly of elements with no coefficients outside the subgroup. -/
theorem integral_range_support (K : Subgroup G) (x : MonoidAlgebra ℂ G) : (∃ a : MonoidAlgebra ℂ K, x = MonoidAlgebra.mapDomainAlgHom ℂ ℂ K.subtype a) ↔ ∀ y : G, y ∉ K → x.coeff y = 0 := by
  have hleft :
      (∃ a : MonoidAlgebra ℂ K,
          x = MonoidAlgebra.mapDomainAlgHom ℂ ℂ K.subtype a) ↔
        x.coeff ∈ Set.range
          (Finsupp.mapDomain (fun t : K => t.val)) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.coeff, rfl⟩
    · rintro ⟨z, hz⟩
      refine ⟨MonoidAlgebra.ofCoeff z, ?_⟩
      apply MonoidAlgebra.coeff_injective
      change x.coeff = Finsupp.mapDomain (fun t : K => t.val) z
      exact hz.symm
  have hrange :
      x.coeff ∈ Set.range (Finsupp.mapDomain (fun t : K => t.val)) ↔
        ∀ y : G, y ∉ Set.range (fun t : K => t.val) → x.coeff y = 0 :=
    Finsupp.mem_range_mapDomain_iff
      (f := fun t : K => t.val) Subtype.val_injective x.coeff
  refine hleft.trans (hrange.trans ?_)
  constructor
  · intro h y hy
    apply h y
    rintro ⟨t, rfl⟩
    exact hy t.property
  · intro h y hy
    apply h y
    intro hyK
    exact hy ⟨⟨y, hyK⟩, rfl⟩

end BMSZ.Counting.JInduction
