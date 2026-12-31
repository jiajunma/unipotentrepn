import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # Left-inverting the subtype cancels A after base change -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {X Y S R T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
    (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X)
variable [FiniteDimensional ℂ X] {Λ : Type} (U : Submodule ℂ X)
    (d : Λ → S ⊗[ℂ] ↥U) (Z : Λ → R ⊗[ℂ] X) (x : X)

/-- Left-inverting the subtype cancels A after base change. -/
theorem corrected_path_lift (p : X →ₗ[ℂ] ↥U) (hp : p.comp U.subtype = LinearMap.id) (t : S ⊗[ℂ] ↥U) : p.lTensor S (U.subtype.lTensor S t) = t := by
  have hp' : ∀ y : ↥U, p (y : X) = y := by
    intro y
    simpa using congrArg (fun f : ↥U →ₗ[ℂ] ↥U => f y) hp
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s y => simp [hp']
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

end BMSZ.Theory.LeviExtension.Effective
