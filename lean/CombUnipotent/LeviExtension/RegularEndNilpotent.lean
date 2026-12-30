import CombUnipotent.LeviExtension.RegularEndPower
import CombUnipotent.LeviExtension.GeometricConjugationMultiply
import CombUnipotent.LeviExtension.RegularPointApply
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.RegularPointScalar
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOperatorApply

/-! # Evaluation preserves the nilpotence exponent -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G W Ω : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}


/-- Evaluation preserves the nilpotence exponent. -/
theorem regular_end_nilpotent (χ : A →ₐ[ℂ] Ω) {u : G → End ℂ W}
    (hu : u ∈ regular A (End ℂ W)) (hu0 : IsNilpotent u) :
    IsNilpotent (regularPointMap χ (End ℂ W) u) := by
  obtain ⟨n, hn⟩ := hu0
  refine ⟨n, ?_⟩
  rw [← (regular_end_power χ hu n).2, hn]
  simp

end BMSZ.Theory.LeviExtension.CompactBase
