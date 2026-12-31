import CombUnipotent.LeviExtension.LatticeParameterKernel
import CombUnipotent.LeviExtension.LatticeTensorFormula

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise
variable {A B C M U : Type} [CommRing A] [CommRing B] [CommRing C]
    [AddCommGroup M] [Module A M] [Module B M]
    [AddCommGroup U] [Module C U]
    {γ : A →+* B} {t : A} {J : Ideal A} {n : ℕ}

/-- Every larger exponent works in the original algebra. -/
theorem uniform_exponent (hi : J ^ n ≤ RingHom.ker γ ⊔ Ideal.span {t}) {m : ℕ} (hm : n ≤ m) : J ^ m ≤ RingHom.ker γ ⊔ Ideal.span {t} := by
  exact le_trans (Ideal.pow_le_pow_right hm) hi

end BMSZ.Theory.LeviExtension.Effective
