import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # Tensor scalar extension commutes with precomposition by the linear inclusion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X S R ι : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    [Fintype ι] [DecidableEq ι] (b : X ≃ₗ[ℂ] (ι → ℂ)) (t : S ⊗[ℂ] X)
variable {Y α : Type} [AddCommGroup Y] [Module ℂ Y]
    (w : Y ≃ₗ[ℂ] (α → ℂ)) (p : X →ₗ[ℂ] Y)
    (W : α → MvPolynomial ι ℂ) (q : MvPolynomial ι ℂ →ₐ[ℂ] S)

/-- Tensor scalar extension commutes with precomposition by the linear inclusion. -/
theorem formal_point_restriction (U : Submodule ℂ X) (v : ↥U × ℂ →ₗ[ℂ] Y) (D : S ⊗[ℂ] ↥U) :
    v.lTensor S ((LinearMap.inl ℂ ↥U ℂ).lTensor S D) =
      (v.comp (LinearMap.inl ℂ ↥U ℂ)).lTensor S D := by
  induction D using TensorProduct.induction_on with
  | zero => simp
  | tmul s u => simp [LinearMap.comp_apply]
  | add D₁ D₂ ih₁ ih₂ => simp [ih₁, ih₂]

end BMSZ.Theory.LeviExtension.Effective
