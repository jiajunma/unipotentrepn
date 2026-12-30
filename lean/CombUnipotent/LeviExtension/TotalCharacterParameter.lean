import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalValue

/-! # Evaluation at the parameter variable gives the parameter value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

/-- Evaluation at the parameter variable gives the parameter value. -/
theorem total_character_parameter
    {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)
    {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra ℂ Ω]
    (ψ : target u c d →+* F) (c₀ : Ω)
    (hc : algebraMap F Ω (ψ (totalCoefficient u c d none)) = c₀) :
    (((algebraMap F Ω).comp ψ).comp
        ((MvPolynomial.aeval (totalCoefficient u c d) :
          MvPolynomial (Option (Dual ℂ X)) ℂ →ₐ[ℂ] target u c d).toRingHom))
      (MvPolynomial.X (none : Option (Dual ℂ X)) :
        MvPolynomial (Option (Dual ℂ X)) ℂ) = c₀ := by
  change algebraMap F Ω (ψ (MvPolynomial.aeval (totalCoefficient u c d)
    (MvPolynomial.X (none : Option (Dual ℂ X)) :
      MvPolynomial (Option (Dual ℂ X)) ℂ))) = c₀
  rw [MvPolynomial.aeval_X, hc]

end BMSZ.Theory.LeviExtension.Effective
