import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Opposite elements act by mutually inverse maps. -/
theorem column_action_cancel (τ : K →* Module.End ℂ Z) (k : K) (x : Z) :
    τ k⁻¹ (τ k x) = x ∧ τ k (τ k⁻¹ x) = x := by
  constructor
  · rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  · rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

end BMSZ.Theory.Paper.JAMS
