import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalValue

/-! # Evaluate a complex constant through the composite character -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)
    {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra ℂ Ω]

/-- Evaluate a complex constant through the composite character. -/
theorem total_character_value
    (ψ : target u c d →+* F)
    (hℂ : ∀ a : ℂ, algebraMap F Ω (ψ (algebraMap ℂ (target u c d) a)) = algebraMap ℂ Ω a) :
    let f : MvPolynomial (Option (Dual ℂ X)) ℂ →ₐ[ℂ] target u c d := MvPolynomial.aeval (totalCoefficient u c d);
    let χ : target u c d →+* Ω := (algebraMap F Ω).comp ψ;
    ∀ a : ℂ, (χ.comp f.toRingHom)
      (MvPolynomial.C a : MvPolynomial (Option (Dual ℂ X)) ℂ) = algebraMap ℂ Ω a := by
  dsimp only
  intro a
  change algebraMap F Ω
      (ψ (MvPolynomial.aeval (totalCoefficient u c d) (MvPolynomial.C a))) =
    algebraMap ℂ Ω a
  rw [MvPolynomial.aeval_C]
  exact hℂ a

end BMSZ.Theory.LeviExtension.Effective
