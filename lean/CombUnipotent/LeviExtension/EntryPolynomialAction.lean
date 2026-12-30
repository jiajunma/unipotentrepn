import CombUnipotent.LeviExtension.ActionExtensionApply
import CombUnipotent.LeviExtension.EffectivePullback

/-! # The pulled-back polynomial action agrees with the original B-action -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω : Type) [Field Ω] [Algebra ℂ Ω] {R : Type} [CommRing R] [Algebra ℂ R]
    {B : Subalgebra ℂ R} (M : Type) [AddCommGroup M] [Module ℂ M] [Module B M]
    [IsScalarTower ℂ B M] {ι : Type}

/-- The pulled-back polynomial action agrees with the original B-action. -/
theorem entry_polynomial_action (b : ι → B) (i : ι) :
    letI : Module (MvPolynomial ι ℂ) M := Module.compHom M (MvPolynomial.aeval b).toRingHom;
    letI : IsScalarTower ℂ (MvPolynomial ι ℂ) M := pullback_tower (MvPolynomial.aeval b) M;
    ∀ (w : Ω ⊗[ℂ] M),
      actionExtension Ω (MvPolynomial ι ℂ) M (MvPolynomial.X i) w =
        actionExtension Ω B M (b i) w := by
  letI : Module (MvPolynomial ι ℂ) M := Module.compHom M (MvPolynomial.aeval b).toRingHom
  letI : IsScalarTower ℂ (MvPolynomial ι ℂ) M := pullback_tower (MvPolynomial.aeval b) M
  intro w
  induction w using TensorProduct.induction_on with
  | zero =>
      rw [map_zero, map_zero]
  | tmul α m =>
      have hsmul : (MvPolynomial.X i : MvPolynomial ι ℂ) • m = (b i) • m := by
        change (MvPolynomial.aeval b (MvPolynomial.X i)) • m = (b i) • m
        rw [MvPolynomial.aeval_X]
      rw [action_extension_apply Ω (MvPolynomial ι ℂ) M (MvPolynomial.X i) α m,
        action_extension_apply Ω B M (b i) α m, hsmul]
  | add u v hu hv =>
      rw [map_add, map_add, hu, hv]

end BMSZ.Theory.LeviExtension.Effective
