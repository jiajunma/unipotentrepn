import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Analysis.Complex.Basic

/-! # Extending the sum of linear images -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

variable {I M : Type} [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Extend the sum of the images of the generators, keeping the
individual relations over the larger field. -/
theorem point_range_base_change (g : I → End ℂ M) :
    (⨆ i, LinearMap.range (g i)).baseChange Ω =
      ⨆ i, LinearMap.range ((g i).baseChange Ω) := by
  rw [Submodule.baseChange_iSup]
  exact iSup_congr fun i ↦ (LinearMap.range_baseChange (g i)).symm

end BMSZ.Theory.LeviExtension.CompactBase
