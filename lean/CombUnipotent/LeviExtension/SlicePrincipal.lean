import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Data.Complex.Basic

/-! # Components detected on principal opens of a family of ordinary points -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
variable {A X : Type} [CommRing A]

/-- Equations vanishing at every point of the family where the given function is nonzero. -/
def principalEquations (χ : X → A →+* ℂ) (s : A) : Ideal A :=
  ⨅ x : X, ⨅ (_ : χ x s ≠ 0), RingHom.ker (χ x)

end BMSZ.Theory.LeviExtension.Effective
