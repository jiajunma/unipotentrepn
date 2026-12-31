import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # Tensoring the subspace inclusion commutes with base change -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X S R : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    (U : Submodule ℂ X) (D : S ⊗[ℂ] ↥U) (z : S)

/-- Tensoring the subspace inclusion commutes with base change. -/
theorem formal_point_submodule (u : S →ₐ[ℂ] R) : (u.toLinearMap.rTensor X) (U.subtype.lTensor S D) = U.subtype.lTensor R ((u.toLinearMap.rTensor ↥U) D) := by
  induction D using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp
  | add D₁ D₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end BMSZ.Theory.LeviExtension.Effective
