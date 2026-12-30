import CombUnipotent.LeviExtension.TotalCharacterValue
import CombUnipotent.LeviExtension.TotalCharacterParameter
import CombUnipotent.LeviExtension.TotalCharacterCoordinate
import CombUnipotent.LeviExtension.TransverseRingPoint
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.TotalValue

/-! # The character and evaluation agree on all polynomials -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)
    {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra ℂ Ω]

/-- The character and evaluation agree on all polynomials. -/
theorem total_character_compatibility (ψ : target u c d →+* F) (x : Ω ⊗[ℂ] X) (c₀ : Ω) (hℂ : ∀ a : ℂ, algebraMap F Ω (ψ (algebraMap ℂ (target u c d) a)) = algebraMap ℂ Ω a) (hc : algebraMap F Ω (ψ (totalCoefficient u c d none)) = c₀) (hx : ∀ l : Dual ℂ X, algebraMap F Ω (ψ (totalCoefficient u c d (some l))) = read l x) : ∀ p : MvPolynomial (Option (Dual ℂ X)) ℂ, algebraMap F Ω (ψ ((MvPolynomial.aeval (totalCoefficient u c d)) p)) = MvPolynomial.aeval (totalValue x c₀) p := by
  have h := transverse_ring_point x c₀
    (((algebraMap F Ω).comp ψ).comp
      ((MvPolynomial.aeval (totalCoefficient u c d) :
        MvPolynomial (Option (Dual ℂ X)) ℂ →ₐ[ℂ] target u c d).toRingHom))
    (total_character_value u c d ψ hℂ)
    (total_character_parameter u c d ψ c₀ hc)
    (total_character_coordinate u c d ψ x hx)
  intro p
  exact h p

end BMSZ.Theory.LeviExtension.Effective
