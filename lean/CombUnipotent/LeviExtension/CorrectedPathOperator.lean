import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # The corrected base-change operator commutes with postcomposition by p -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {X Y S R T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
    (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X)

/-- The corrected base-change operator commutes with postcomposition by p. -/
theorem corrected_path_operator (p : X →ₗ[ℂ] Y) :
    p.lTensor R (u.toLinearMap.rTensor X D) = u.toLinearMap.rTensor Y (p.lTensor S D) := by
  induction D using TensorProduct.induction_on with
  | zero => simp
  | tmul s x => simp
  | add D₁ D₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end BMSZ.Theory.LeviExtension.Effective
