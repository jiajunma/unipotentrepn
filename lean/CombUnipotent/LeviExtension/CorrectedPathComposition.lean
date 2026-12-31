import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # Base-change linear maps compose in the given orientation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {X Y S R T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
    (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X)

/-- Base-change linear maps compose in the given orientation. -/
theorem corrected_path_composition {X S R T : Type} [AddCommGroup X] [Module ℂ X] [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T] (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X) : v.toLinearMap.rTensor X (u.toLinearMap.rTensor X D) = (v.comp u).toLinearMap.rTensor X D := by
  induction D using TensorProduct.induction_on with
  | zero => simp
  | tmul s x => simp
  | add D₁ D₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end BMSZ.Theory.LeviExtension.Effective
