import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.LeviExtension.CorrectedPathImage
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # Injectivity of d implies injectivity of Z -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {X Y S R T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
    (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X)
variable [FiniteDimensional ℂ X] {Λ : Type} (U : Submodule ℂ X)
    (d : Λ → S ⊗[ℂ] ↥U) (Z : Λ → R ⊗[ℂ] X) (x : X)

/-- Injectivity of d implies injectivity of Z. -/
theorem corrected_path_family (hu : Function.Injective u)
    (hZ : ∀ i, (u.toLinearMap.rTensor X) (U.subtype.lTensor S (d i)) + (1 : R) ⊗ₜ[ℂ] x = Z i)
    (hd : Function.Injective d) : Function.Injective Z := by
  intro i j hij
  exact hd ((corrected_path_image u U d Z x hu hZ i j).mp hij)

end BMSZ.Theory.LeviExtension.Effective
