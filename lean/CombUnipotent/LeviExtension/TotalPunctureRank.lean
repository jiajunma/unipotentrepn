import CombUnipotent.LeviExtension.TotalCharacterCompatibility
import CombUnipotent.LeviExtension.TotalCoordinateLocalization
import CombUnipotent.LeviExtension.TotalChartRank
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.TotalValue

/-! # Identify the restricted scalar algebra and apply the general restriction-rank formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)
    {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra ℂ Ω]

/-- Identify the restricted scalar algebra and apply the general restriction-rank formula. -/
theorem total_puncture_rank
    (N : Type) [AddCommGroup N] [Module (target u c d) N]
    (hcd : c * d = 1) (ψ : target u c d →+* F)
    (x : Ω ⊗[ℂ] X) (c₀ : Ω)
    (hℂ : ∀ a : ℂ, algebraMap F Ω (ψ (algebraMap ℂ (target u c d) a)) = algebraMap ℂ Ω a)
    (hc : algebraMap F Ω (ψ (totalCoefficient u c d none)) = c₀)
    (hx : ∀ l : Dual ℂ X, algebraMap F Ω (ψ (totalCoefficient u c d (some l))) = read l x) :
    let P := MvPolynomial (Option (Dual ℂ X)) ℂ;
    let f : P →ₐ[ℂ] target u c d := MvPolynomial.aeval (totalCoefficient u c d);
    let χ : target u c d →+* Ω := (algebraMap F Ω).comp ψ;
    letI : Module P N := Module.compHom N f.toRingHom;
    letI : Algebra P Ω := (MvPolynomial.aeval (totalValue x c₀)).toRingHom.toAlgebra;
    puncture_rank N ψ = finrank Ω (Ω ⊗[P] N) := by
  let P := MvPolynomial (Option (Dual ℂ X)) ℂ
  let f : P →ₐ[ℂ] target u c d := MvPolynomial.aeval (totalCoefficient u c d)
  let χ : target u c d →+* Ω := (algebraMap F Ω).comp ψ
  let T : P := MvPolynomial.X none
  letI : Module P N := Module.compHom N f.toRingHom
  letI : Algebra P Ω :=
    (MvPolynomial.aeval (totalValue x c₀)).toRingHom.toAlgebra
  letI : IsLocalization.Away (f.rangeRestrict T) (target u c d) :=
    total_coordinate_localization u c d hcd
  exact total_chart_rank P (target u c d) F Ω N f T ψ
    (MvPolynomial.aeval (totalValue x c₀)).toRingHom
    (total_character_compatibility u c d ψ x c₀ hℂ hc hx)

end BMSZ.Theory.LeviExtension.Effective
