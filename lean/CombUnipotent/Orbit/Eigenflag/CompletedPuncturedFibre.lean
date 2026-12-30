import Mathlib.LinearAlgebra.Dimension.Finrank
import CombUnipotent.Orbit.Eigenflag.FibreAwayCharacter
import CombUnipotent.Orbit.Eigenflag.FibreAwayDenominator
import CombUnipotent.Orbit.Eigenflag.FibreCompletionTensor
import CombUnipotent.Orbit.Eigenflag.FibreExtensionTensor
import CombUnipotent.Orbit.Eigenflag.FibreRestrictionTensor
import CombUnipotent.Orbit.Eigenflag.FibreMoveCoefficient
import CombUnipotent.Orbit.Eigenflag.FibreFractionInverse
import CombUnipotent.Orbit.Eigenflag.FibreLocalizedCancel

/-! # Passing from a completed graph to the punctured affine module -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    {M : Type*} [AddCommGroup M] [Module A M]
    (C : Type*) [CommRing C] [Algebra A C]
    {N : Type*} [AddCommGroup N] [Module A N] [Module C N] [IsScalarTower A C N]

/-- The fibre over an intermediate algebra is the original fibre
whenever the new module is obtained by extension of scalars. -/
theorem fibre_via_algebra [Algebra C K] [IsScalarTower A C K]
    (f : M →ₗ[A] N) (hf : IsBaseChange C f) :
    ∃ e : (K ⊗[A] M) ≃ₗ[K] (K ⊗[C] N),
      (∀ (c : K) x, e (c ⊗ₜ[A] x) = c ⊗ₜ[C] f x) ∧
      ∀ (c : K) x, e.symm (c ⊗ₜ[C] f x) = c ⊗ₜ[A] x := by
  let a := TensorProduct.AlgebraTensorModule.cancelBaseChange A C K K M
  let b := LinearEquiv.baseChange C K _ _ hf.equiv
  refine ⟨a.symm.trans b, ?_, ?_⟩
  · intro c x
    exact fibre_extension_tensor M C f hf c x
  · intro c x
    change a (b.symm (c ⊗ₜ[C] f x)) = _
    dsimp only [b]
    rw [← LinearEquiv.baseChange_symm, fibre_restriction_tensor]
    change TensorProduct.AlgebraTensorModule.cancelBaseChange A C K K M _ = _
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

variable (B : Type*) [CommRing B] [Algebra A B] [Algebra B K] [IsScalarTower A B K]

set_option maxHeartbeats 800000 in
/-- Evaluate after completion or after inverting the parameter.
The inverse divides by the value of the denominator, even if the
localization map has a kernel. -/
theorem completed_punctured_fibre (s : A) (hs : algebraMap A K s ≠ 0)
    [IsLocalization.Away s C] (f : M →ₗ[A] N)
    [IsLocalizedModule (Submonoid.powers s) f] :
    ∃ ψ : C →+* K, (∀ a : A, ψ (algebraMap A C a) = algebraMap A K a) ∧
      letI := ψ.toAlgebra
      ∃ E : (K ⊗[B] (B ⊗[A] M)) ≃ₗ[K] (K ⊗[C] N),
        (∀ (c : K) (b : B) x, E (c ⊗ₜ[B] (b ⊗ₜ[A] x)) =
          (algebraMap B K b * c) ⊗ₜ[C] f x) ∧
        (∀ (c : K) x (u : Submonoid.powers s), E.symm (c ⊗ₜ[C] IsLocalizedModule.mk' f x u) =
          (algebraMap A K u.val)⁻¹ • (c ⊗ₜ[B] ((1 : B) ⊗ₜ[A] x))) ∧
        finrank K (K ⊗[B] (B ⊗[A] M)) = finrank K (K ⊗[C] N) := by
  obtain ⟨ψ,hψ⟩ := fibre_away_character s hs C
  refine ⟨ψ,hψ,?_⟩
  let _ := ψ.toAlgebra
  let _ : IsScalarTower A C K := IsScalarTower.of_algebraMap_eq fun a ↦ (hψ a).symm
  have hf := IsLocalizedModule.isBaseChange (Submonoid.powers s) C f
  obtain ⟨e,he,he'⟩ := fibre_via_algebra (K := K) C f hf
  let a := TensorProduct.AlgebraTensorModule.cancelBaseChange A B K K M
  let E := a.trans e
  refine ⟨E, ?_, ?_, E.finrank_eq⟩
  · intro c b x
    change e (TensorProduct.AlgebraTensorModule.cancelBaseChange A B K K M _) = _
    rw [fibre_completion_tensor, he]
  · intro c x u
    have hu := fibre_away_denominator hs u
    refine (fibre_fraction_inverse C E.symm.toLinearMap c u.val hu _ (f x)
      (fibre_localized_cancel f x u) (fibre_move_coefficient C c u.val _)).trans ?_
    change _ • a.symm (e.symm (c ⊗ₜ[C] f x)) = _
    rw [he']
    rfl

end BMSZ.Orbit.Eigenflag
