import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # A left inverse survives tensoring with X -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {X Y S R T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
    (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X)
variable [FiniteDimensional ℂ X] {Λ : Type} (U : Submodule ℂ X)
    (d : Λ → S ⊗[ℂ] ↥U) (Z : Λ → R ⊗[ℂ] X) (x : X)

/-- A left inverse survives tensoring with X. -/
theorem corrected_path_injective (hu : Function.Injective u) : Function.Injective (u.toLinearMap.rTensor X) := by
  have hf : Function.Injective u.toLinearMap := by
    intro s t hst
    exact hu hst
  obtain ⟨p, hp⟩ := u.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hp' (s : S) : p (u s) = s := by
    simpa using LinearMap.congr_fun hp s
  have hleft : ∀ z : S ⊗[ℂ] X,
      (p.rTensor X) ((u.toLinearMap.rTensor X) z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s x => simp [hp']
    | add z w hz hw => simp only [map_add, hz, hw]
  intro z z' hzz'
  calc
    z = (p.rTensor X) ((u.toLinearMap.rTensor X) z) := (hleft z).symm
    _ = (p.rTensor X) ((u.toLinearMap.rTensor X) z') := congrArg (p.rTensor X) hzz'
    _ = z' := hleft z'

end BMSZ.Theory.LeviExtension.Effective
