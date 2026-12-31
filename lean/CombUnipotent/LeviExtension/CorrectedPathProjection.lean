import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.LeviExtension.CorrectedPathOperator
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # Base change commutes with the entry evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {X Y S R T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
    (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X)

/-- Base change commutes with the entry evaluation. -/
theorem corrected_path_projection (p : X →ₗ[ℂ] Y) (l : Dual ℂ Y) (a : S) (h : read l (p.lTensor S D) = a) (ha : u a = 0) : read l (p.lTensor R (u.toLinearMap.rTensor X D)) = 0 := by
  have hcomp : ∀ E : S ⊗[ℂ] X,
      read l (p.lTensor R ((u.toLinearMap.rTensor X) E)) =
        u (read l ((p.lTensor S) E)) := by
    intro E
    induction E using TensorProduct.induction_on with
    | zero => simp
    | tmul s x => simp [read_pure, map_smul]
    | add E₁ E₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hcomp D, h, ha]

end BMSZ.Theory.LeviExtension.Effective
