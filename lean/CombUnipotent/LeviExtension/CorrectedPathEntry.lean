import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # Base change commutes with reading after substituting a -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {X Y S R T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
    (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X)

/-- Base change commutes with reading after substituting a. -/
theorem corrected_path_entry (l : Dual ℂ X) (a : S) (h : read l D = a) :
    read l ((u.toLinearMap.rTensor X) D) = u a := by
  rw [← h]
  clear h
  induction D using TensorProduct.induction_on with
  | zero => simp
  | tmul s x => simp [read_pure, map_smul]
  | add D₁ D₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end BMSZ.Theory.LeviExtension.Effective
