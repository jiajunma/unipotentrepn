import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularPointApply
import CombUnipotent.LeviExtension.GeometricConjugationMultiply
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.RegularPointScalar
import CombUnipotent.LeviExtension.RegularOperatorApply

/-! # The identity function is regular and evaluates to the unit -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G W Ω : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}


/-- The identity function is regular and evaluates to the unit. -/
theorem middle_point_constant (χ : A →ₐ[ℂ] Ω) :
    (1 : G → End ℂ W) ∈ regular A (End ℂ W) ∧
      regularPointMap χ (End ℂ W) (1 : G → End ℂ W) = 1 := by
  constructor
  · change Function.const G (1 : End ℂ W) ∈
      Submodule.span A (Set.range (Function.const G : End ℂ W → G → End ℂ W))
    exact Submodule.subset_span (Set.mem_range_self _)
  · change regularPointMap χ (End ℂ W) (fun _ ↦ (1 : End ℂ W)) = 1
    rw [regular_point_apply χ (1 : End ℂ W), Algebra.TensorProduct.one_def]

end BMSZ.Theory.LeviExtension.CompactBase
