import CombUnipotent.LeviExtension.Fibres

/-! # Vanishing powers and finite layers under restriction of scalars -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.SectionTen.Moment Module
open scoped Classical

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [AddCommGroup N] [Module ℂ N] [Module B N] [IsScalarTower ℂ B N]
    {φ : A →ₐ[ℂ] B} {e : M ≃ₗ[ℂ] N}

namespace Descent
variable (h : Descent φ e)
include h

theorem power_zero (J : Ideal B) (n : ℕ) :
    power M (J.comap φ.toRingHom) n = ⊥ ↔ power N J n = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot,← Submodule.subsingleton_iff_eq_bot]
  exact (h.onPower J n).toEquiv.subsingleton_congr

omit [IsScalarTower ℂ A M] [IsScalarTower ℂ B N] in
theorem finite_iff (σ : B →+* A) (hσ : ∀ b, φ (σ b) = b) :
    Module.Finite A M ↔ Module.Finite B N := by
  constructor
  · intro ha
    let f : M →ₛₗ[φ.toRingHom] N := {
      toFun := e
      map_add' := e.map_add
      map_smul' := h.compatible }
    exact Module.Finite.of_surjective f e.surjective
  intro hb
  let g : N →ₛₗ[σ] M := {
    toFun := e.symm
    map_add' := e.symm.map_add
    map_smul' := by
      intro b x
      apply e.injective
      rw [e.apply_symm_apply,h.compatible,hσ,e.apply_symm_apply] }
  exact Module.Finite.of_surjective g e.symm.surjective

theorem finite_layer (σ : B →+* A) (hσ : ∀ b, φ (σ b) = b) (J : Ideal B) (n : ℕ) :
    Module.Finite A (Layer M (J.comap φ.toRingHom) n) ↔ Module.Finite B (Layer N J n) :=
  (h.layer_compatible J n).finite_iff σ hσ

end Descent

end BMSZ.Theory.LeviExtension
