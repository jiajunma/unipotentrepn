import CombUnipotent.LeviExtension.ActionExtensionApply
import CombUnipotent.LeviExtension.EffectivePullback

/-! # Polynomial evaluation sends the variable X i to z i -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω : Type) [Field Ω] [Algebra ℂ Ω] {R : Type} [CommRing R] [Algebra ℂ R]
    {B : Subalgebra ℂ R} (M : Type) [AddCommGroup M] [Module ℂ M] [Module B M]
    [IsScalarTower ℂ B M] {ι : Type}

/-- Polynomial evaluation sends the variable X i to z i. -/
theorem entry_polynomial_point (Ω : Type) [Field Ω] [Algebra ℂ Ω] {ι : Type} (z : ι → Ω) (i : ι) :
    letI : Algebra (MvPolynomial ι ℂ) Ω := (MvPolynomial.aeval z).toRingHom.toAlgebra
    algebraMap (MvPolynomial ι ℂ) Ω (MvPolynomial.X i) = z i := by
  letI : Algebra (MvPolynomial ι ℂ) Ω := (MvPolynomial.aeval z).toRingHom.toAlgebra
  change MvPolynomial.aeval z (MvPolynomial.X i) = z i
  exact MvPolynomial.aeval_X z i

end BMSZ.Theory.LeviExtension.Effective
