import CombUnipotent.LeviExtension.EffectiveOrbit
import CombUnipotent.LeviExtension.StableCoefficientRegular

/-! # Tensor coefficients act by regular scalar coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

open Analysis.SectionTen.Moment OrbitFibre
open scoped TensorProduct
variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    (s : Cover G Q) {H : Subgroup G}
    {S : Type} [CommRing S] [Algebra ℂ S]

/-- Tensor coefficients act by regular scalar coefficients. -/
theorem stable_coefficient_action (A : Subalgebra ℂ (G → ℂ)) (N : Type)
    [AddCommGroup N] [Module ℂ N] [Module S N] [IsScalarTower ℂ S N]
    (e : G → (End ℂ V ≃ₐ[ℂ] End ℂ V)) (l : Coordinate V)
    (he : ∀ y : End ℂ V, (fun g ↦ l (e g y)) ∈ A)
    (v : S ⊗[ℂ] (End ℂ V)) :
    ∀ f : G → N, f ∈ regular A N →
      (fun g ↦ read l (act S (e g) v) • f g) ∈ regular A N := by
  induction v using TensorProduct.induction_on with
  | zero =>
      intro f hf
      have h0 : (fun g ↦ read l (act S (e g) (0 : S ⊗[ℂ] (End ℂ V))) • f g) = (0 : G → N) := by
        funext g
        simp [map_zero]
      rw [h0]
      exact (regular A N).zero_mem
  | tmul b y =>
      intro f hf
      have hf_b : (fun g ↦ b • f g) ∈ regular A N :=
        stable_coefficient_regular A N b f hf
      let α : A := ⟨fun g ↦ l (e g y), he y⟩
      have hα : α • (fun g ↦ b • f g) ∈ regular A N :=
        (regular A N).smul_mem α hf_b
      have hfun :
          (fun g ↦ read l (act S (e g) (b ⊗ₜ[ℂ] y)) • f g)
            = α • (fun g ↦ b • f g) := by
        funext g
        rw [act_pure, read_pure]
        change (l (e g y) • b) • f g = l (e g y) • (b • f g)
        exact IsScalarTower.smul_assoc _ _ _
      rw [hfun]
      exact hα
  | add v₁ v₂ ih₁ ih₂ =>
      intro f hf
      have hadd :
          (fun g ↦ read l (act S (e g) (v₁ + v₂)) • f g)
            = (fun g ↦ read l (act S (e g) v₁) • f g)
              + (fun g ↦ read l (act S (e g) v₂) • f g) := by
        funext g
        simp [map_add, add_smul]
      rw [hadd]
      exact (regular A N).add_mem (ih₁ f hf) (ih₂ f hf)

end BMSZ.Theory.LeviExtension.CompactBase
