import CombUnipotent.LeviExtension.ActionExtensionApply
import CombUnipotent.LeviExtension.EffectivePullback

/-! # Complex scalars pass through polynomial evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω : Type) [Field Ω] [Algebra ℂ Ω] {R : Type} [CommRing R] [Algebra ℂ R]
    {B : Subalgebra ℂ R} (M : Type) [AddCommGroup M] [Module ℂ M] [Module B M]
    [IsScalarTower ℂ B M] {ι : Type}

/-- Complex scalars pass through polynomial evaluation. -/
theorem entry_polynomial_tower (z : ι → Ω) :
    letI : Algebra (MvPolynomial ι ℂ) Ω :=
      (MvPolynomial.aeval z).toRingHom.toAlgebra
    IsScalarTower ℂ (MvPolynomial ι ℂ) Ω := by
  letI : Algebra (MvPolynomial ι ℂ) Ω :=
    (MvPolynomial.aeval z).toRingHom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro c
  first
  | exact ((MvPolynomial.aeval z).commutes c).symm
  | exact (MvPolynomial.aeval z).commutes c

end BMSZ.Theory.LeviExtension.Effective
