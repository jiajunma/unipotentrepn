import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # Base change commutes with reading coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {X Y S R T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
    (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X)

/-- Base change commutes with reading coefficients. -/
theorem corrected_path_absolute (Z : R ⊗[ℂ] X) (x : X)
    (h : (u.toLinearMap.rTensor X) D + (1 : R) ⊗ₜ[ℂ] x = Z) :
    ∀ l : Dual ℂ X, u (read l D) = read l (Z - ((1 : R) ⊗ₜ[ℂ] x)) := by
  intro l
  have hZ : Z - ((1 : R) ⊗ₜ[ℂ] x) = (u.toLinearMap.rTensor X) D := by
    rw [← h]
    exact add_sub_cancel_right _ _
  rw [hZ]
  exact (corrected_path_entry (u := u) (D := D) l (read l D) rfl).symm

end BMSZ.Theory.LeviExtension.Effective
