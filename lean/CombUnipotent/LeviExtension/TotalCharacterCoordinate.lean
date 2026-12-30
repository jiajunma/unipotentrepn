import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalValue

/-! # Evaluate the composite character on one coordinate variable -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)
    {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra ℂ Ω]

/-- Evaluate the composite character on one coordinate variable. -/
theorem total_character_coordinate
    (ψ : target u c d →+* F) (x : Ω ⊗[ℂ] X)
    (hx : ∀ l : Dual ℂ X, algebraMap F Ω (ψ (totalCoefficient u c d (some l))) = read l x) :
    ∀ l : Dual ℂ X,
      (((algebraMap F Ω).comp ψ).comp
        ((MvPolynomial.aeval (totalCoefficient u c d) :
          MvPolynomial (Option (Dual ℂ X)) ℂ →ₐ[ℂ] target u c d).toRingHom))
        (MvPolynomial.X (some l) : MvPolynomial (Option (Dual ℂ X)) ℂ) = read l x := by
  intro l
  change algebraMap F Ω (ψ (MvPolynomial.aeval (totalCoefficient u c d)
    (MvPolynomial.X (some l) : MvPolynomial (Option (Dual ℂ X)) ℂ))) = read l x
  rw [MvPolynomial.aeval_X]
  exact hx l

end BMSZ.Theory.LeviExtension.Effective
