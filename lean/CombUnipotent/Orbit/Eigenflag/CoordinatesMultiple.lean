import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic

/-! # Division of coefficients by a scalar -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- Lift scalar divisibilities at each coordinate to a single scalar multiple of functions. -/
theorem coordinates_multiple {R S ι : Type*} [CommRing R] [CommRing S] {s : R}
    (q : R →+* S) (hq : ∀ x, q x = 0 ↔ s ∣ x)
    (c : ι → R) (hc : ∀ i, q (c i) = 0) :
  ∃ d : ι → R, c = s • d := by
  have h : ∀ i, ∃ r, c i = s * r := fun i => (hq (c i)).mp (hc i)
  choose d hd using h
  refine ⟨d, ?_⟩
  funext i
  change c i = s * d i
  exact hd i

end BMSZ.Orbit.Eigenflag
