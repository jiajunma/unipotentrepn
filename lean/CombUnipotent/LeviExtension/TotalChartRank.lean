import CombUnipotent.LeviExtension.TotalCoefficientSurjective
import CombUnipotent.LeviExtension.TotalLocalizationScalar
import CombUnipotent.LeviExtension.TotalChartTower
import CombUnipotent.LeviExtension.TotalChartComparison
import CombUnipotent.LeviExtension.TransverseFibreRank
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Puncture rank agrees with the chart tensor rank -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P B F Ω N : Type) [CommRing P] [CommRing B] [Algebra ℂ P] [Algebra ℂ B]
    [Field F] [Field Ω] [Algebra F Ω] [AddCommGroup N] [Module B N]

/-- Puncture rank agrees with the chart tensor rank. -/
theorem total_chart_rank (f : P →ₐ[ℂ] B) (t : P)
    [IsLocalization.Away (f.rangeRestrict t) B] (ψ : B →+* F) (α : P →+* Ω)
    (hα : ∀ p : P, algebraMap F Ω (ψ (f p)) = α p) :
    letI : Algebra P f.range := f.rangeRestrict.toRingHom.toAlgebra
    letI : Module f.range N := Module.compHom N (algebraMap f.range B)
    letI : Module P N := Module.compHom N f.toRingHom
    letI : Algebra P Ω := α.toAlgebra
    puncture_rank N ψ = finrank Ω (Ω ⊗[P] N) := by
  letI : Algebra P f.range := f.rangeRestrict.toRingHom.toAlgebra
  letI : Module f.range N := Module.compHom N (algebraMap f.range B)
  letI : Module P N := Module.compHom N f.toRingHom
  letI : Algebra P Ω := α.toAlgebra
  haveI : IsScalarTower f.range B N := total_localization_scalar P B N f
  haveI : IsScalarTower P f.range N := total_chart_tower P B N f
  exact @transverse_fibre_rank P f.range B F Ω N
    _ _ _ _ _ _ _ _ _ _ _ _
    (total_chart_tower P B N f)
    (total_localization_scalar P B N f)
    (total_coefficient_surjective P B f)
    (f.rangeRestrict t) _ ψ α
    (total_chart_comparison P B F Ω f ψ α hα)

end BMSZ.Theory.LeviExtension.Effective
