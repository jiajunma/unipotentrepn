import CombUnipotent.Unitary.UFColumnTest
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Transfer an inverse matrix coefficient to a column action. -/
theorem matrixColumnAction_value [Fintype I] (T : K → Matrix I I ℂ) (τ : K →* Module.End ℂ (I → ℂ)) (hτ : ∀ k, τ k = matrixColumnAction T k) (a : I → ℂ) (v : I → ℂ) (f : K → ℂ) (h : ∀ k : K, matrixTest a (T k⁻¹) v = f k) (k : K) : matrixRow a (τ k⁻¹ v) = f k := by
  rw [hτ k⁻¹, matrixColumnAction_test]
  exact h k

end BMSZ.Theory.Paper.JAMS
