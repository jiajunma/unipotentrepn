import CombUnipotent.LeviExtension.PolynomialChartScalar
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalCoefficient
import Mathlib.RingTheory.Localization.Away.Basic

/-! # The localized scalar actions form a scalar tower -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {P A C D F Ω N : Type} [CommRing P] [CommRing A] [CommRing C] [CommRing D]
    [Algebra A C] [Field F] [Field Ω] [Algebra F Ω]
    [AddCommGroup N] [Module D N]

/-- The localized scalar actions form a scalar tower. -/
theorem polynomial_chart_module (γ : A →+* D) (s : A) [IsLocalization.Away s C] (hγ : IsUnit (γ s)) :
    letI : Module A N := Module.compHom N γ
    letI : Module C N := Module.compHom N (IsLocalization.Away.lift (S := C) (g := γ) s hγ)
    IsScalarTower A C N := by
  let δ := IsLocalization.Away.lift (S := C) (g := γ) s hγ
  letI : Module A N := Module.compHom N γ
  letI : Module C N := Module.compHom N δ
  constructor
  intro a c n
  change δ (a • c) • n = γ a • (δ c • n)
  rw [Algebra.smul_def, map_mul, polynomial_chart_scalar (C := C) γ s hγ, mul_smul]

end BMSZ.Theory.LeviExtension.Effective
