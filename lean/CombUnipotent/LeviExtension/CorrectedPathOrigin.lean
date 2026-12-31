import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.LeviExtension.CorrectedPathComposition
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # Compose the two base changes and rewrite with he and h -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {X Y S R T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
    (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X)

/-- Compose the two base changes and rewrite with he and h. -/
theorem corrected_path_origin (w : S →ₐ[ℂ] T) (he : v.comp u = w) (h : w.toLinearMap.rTensor X D = 0) : v.toLinearMap.rTensor X (u.toLinearMap.rTensor X D) = 0 := by
  rw [corrected_path_composition u v D, he, h]

end BMSZ.Theory.LeviExtension.Effective
