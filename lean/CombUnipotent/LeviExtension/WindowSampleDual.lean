import CombUnipotent.LeviExtension.ValueBasis
import CombUnipotent.LeviExtension.VectorMean

/-! # Apply the value-basis theorem in the finite-dimensional dual space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} (W : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ W]

/-- Apply the value-basis theorem in the finite-dimensional dual space. -/
theorem window_sample_dual (x : K → Dual ℂ W) :
    ∃ (n : ℕ) (a : Fin n → K) (l : Fin n → Dual ℂ (Dual ℂ W)),
      ∀ g, x g = ∑ i, l i (x g) • x (a i) := by
  letI : FiniteDimensional ℂ (Dual ℂ W) := by infer_instance
  letI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range x)) := by infer_instance
  exact Effective.value_basis (𝕜 := ℂ) x

end BMSZ.Theory.LeviExtension.CompactBase
