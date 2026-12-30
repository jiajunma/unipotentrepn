import CombUnipotent.Orbit.Eigenflag.DifferenceIdeal
import Mathlib.Algebra.BigOperators.Pi

/-! # The fixed scheme on a moved factor -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
variable {B : Type*} [CommRing B] {ι : Type*}

/-- The idempotent of a moved factor cuts that factor out entirely. -/
theorem difference_at_moved (π : Equiv.Perm ι) (u : B →+* B) (i : ι) (hi : π i ≠ i) :
  (difference_ideal (product_action π u)).map (Pi.evalRingHom (fun _ : ι ↦ B) i) = ⊤ := by
  classical
  rw [Ideal.eq_top_iff_one]
  have h := Ideal.mem_map_of_mem (Pi.evalRingHom (fun _ : ι ↦ B) i)
    (difference_mem (product_action π u) (Pi.single i 1))
  have heq : Pi.evalRingHom (fun _ : ι ↦ B) i
      (Pi.single i 1 - product_action π u (Pi.single i 1)) = (1 : B) := by
    change (Pi.single i (1 : B) : ι → B) i - u ((Pi.single i (1 : B) : ι → B) (π i)) = 1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hi, map_zero, sub_zero]
  rw [heq] at h
  exact h

end BMSZ.Orbit.Eigenflag
