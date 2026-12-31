import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.LeviExtension.CorrectedPathInjective
import CombUnipotent.LeviExtension.CorrectedPathSubmodule
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # The corrected path image reflects equality -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {X Y S R T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
    (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X)
variable [FiniteDimensional ℂ X] {Λ : Type} (U : Submodule ℂ X)
    (d : Λ → S ⊗[ℂ] ↥U) (Z : Λ → R ⊗[ℂ] X) (x : X)

/-- The corrected path image reflects equality. -/
theorem corrected_path_image {X : Type} [AddCommGroup X] [Module ℂ X] [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] (u : S →ₐ[ℂ] R) [FiniteDimensional ℂ X] {Λ : Type} (U : Submodule ℂ X) (d : Λ → S ⊗[ℂ] ↥U) (Z : Λ → R ⊗[ℂ] X) (x : X) (hu : Function.Injective u) (hZ : ∀ i, (u.toLinearMap.rTensor X) ((U.subtype.lTensor S) (d i)) + (1 : R) ⊗ₜ[ℂ] x = Z i) (i j : Λ) : Z i = Z j ↔ d i = d j := by
  have hA := corrected_path_submodule (S := S) U
  have hB := corrected_path_injective (X := X) (u := u) hu
  constructor
  · intro hij
    apply hA
    apply hB
    have hsum :
        (u.toLinearMap.rTensor X) ((U.subtype.lTensor S) (d i)) + (1 : R) ⊗ₜ[ℂ] x =
          (u.toLinearMap.rTensor X) ((U.subtype.lTensor S) (d j)) + (1 : R) ⊗ₜ[ℂ] x := by
      calc
        (u.toLinearMap.rTensor X) ((U.subtype.lTensor S) (d i)) + (1 : R) ⊗ₜ[ℂ] x =
            Z i := hZ i
        _ = Z j := hij
        _ = (u.toLinearMap.rTensor X) ((U.subtype.lTensor S) (d j)) + (1 : R) ⊗ₜ[ℂ] x :=
          (hZ j).symm
    exact add_right_cancel hsum
  · intro hd
    calc
      Z i = (u.toLinearMap.rTensor X) ((U.subtype.lTensor S) (d i)) + (1 : R) ⊗ₜ[ℂ] x :=
        (hZ i).symm
      _ = (u.toLinearMap.rTensor X) ((U.subtype.lTensor S) (d j)) + (1 : R) ⊗ₜ[ℂ] x := by
        rw [hd]
      _ = Z j := hZ j

end BMSZ.Theory.LeviExtension.Effective
