import CombUnipotent.Orbit.Eigenflag.DifferenceIdeal
import Mathlib.Algebra.BigOperators.Pi

/-! # Coordinate ideals on a fixed factor -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
variable {B : Type*} [CommRing B] {ι : Type*}

/-- A fixed factor contributes its own ideal of differences. -/
theorem difference_at_fixed (π : Equiv.Perm ι) (u : B →+* B) (i : ι) (hi : π i = i) :
  (difference_ideal (product_action π u)).map (Pi.evalRingHom (fun _ : ι ↦ B) i) = difference_ideal u := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    apply difference_comap
    intro x
    change product_action π u x i = u (x i)
    rw [product_action_apply, hi]
  · apply difference_le.mpr
    intro y
    have hmem := difference_mem (product_action π u) (fun _ : ι ↦ y)
    have hmap := Ideal.mem_map_of_mem (Pi.evalRingHom (fun _ : ι ↦ B) i) hmem
    have heq : (Pi.evalRingHom (fun _ : ι ↦ B) i) ((fun _ : ι ↦ y) - product_action π u (fun _ : ι ↦ y)) = y - u y := rfl
    rwa [heq] at hmap

end BMSZ.Orbit.Eigenflag
