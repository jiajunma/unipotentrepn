import CombUnipotent.Orbit.Eigenflag.ProductIdeal
import CombUnipotent.Orbit.Eigenflag.DifferenceAtFixed
import CombUnipotent.Orbit.Eigenflag.DifferenceAtMoved
import CombUnipotent.Orbit.Eigenflag.UniformPower

/-! # The difference ideal on the product -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*}

/-- Membership in the difference ideal amounts to the tests at the fixed indices. -/
theorem fixed_product_mem_iff [Finite ι] (π : Equiv.Perm ι) (u : B →+* B) (x : ι → B) :
  x ∈ difference_ideal (product_action π u) ↔ ∀ i, π i = i → x i ∈ difference_ideal u := by
  rw [mem_product_ideal_iff]
  constructor
  · intro h i hi
    specialize h i
    rw [difference_at_fixed π u i hi] at h
    exact h
  · intro h i
    by_cases hi : π i = i
    · rw [difference_at_fixed π u i hi]
      exact h i hi
    · rw [difference_at_moved π u i hi]
      exact Submodule.mem_top

end BMSZ.Orbit.Eigenflag
