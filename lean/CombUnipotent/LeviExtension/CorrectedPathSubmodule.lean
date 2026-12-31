import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.LeviExtension.CorrectedPathLift
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # A split inclusion remains split after tensoring -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {X Y S R T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
    (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X)
variable [FiniteDimensional ℂ X] {Λ : Type} (U : Submodule ℂ X)
    (d : Λ → S ⊗[ℂ] ↥U) (Z : Λ → R ⊗[ℂ] X) (x : X)

/-- A split inclusion remains split after tensoring. -/
theorem corrected_path_submodule {X S : Type} [AddCommGroup X] [Module ℂ X] [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ X] (U : Submodule ℂ X) : Function.Injective (U.subtype.lTensor S) := by
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  have hleft : ∀ z : S ⊗[ℂ] ↥U, (p.lTensor S) (U.subtype.lTensor S z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s u' =>
        have hp' : p (U.subtype u') = u' := by
          simpa using congrArg (fun f : ↥U →ₗ[ℂ] ↥U => f u') hp
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hp']
    | add z₁ z₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
  intro z w hzw
  have h := congrArg (fun t : S ⊗[ℂ] X => p.lTensor S t) hzw
  simpa only [hleft] using h

end BMSZ.Theory.LeviExtension.Effective
