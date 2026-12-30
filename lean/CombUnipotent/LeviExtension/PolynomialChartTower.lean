import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Away.Basic

/-! # The three scalar actions form a tower -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {P A C D F Ω N : Type} [CommRing P] [CommRing A] [CommRing C] [CommRing D]
    [Algebra A C] [Field F] [Field Ω] [Algebra F Ω]
    [AddCommGroup N] [Module D N]

/-- The three scalar actions form a tower. -/
theorem polynomial_chart_tower (π : P →+* A) (γ : A →+* D) (f : P →+* D)
    (hf : ∀ p : P, γ (π p) = f p) :
    letI : Algebra P A := π.toAlgebra
    letI : Module A N := Module.compHom N γ
    letI : Module P N := Module.compHom N f
    IsScalarTower P A N := by
  letI : Algebra P A := π.toAlgebra
  letI : Module A N := Module.compHom N γ
  letI : Module P N := Module.compHom N f
  constructor
  intro p a n
  change γ (π p * a) • n = f p • γ a • n
  rw [map_mul, hf p, mul_smul]

end BMSZ.Theory.LeviExtension.Effective
