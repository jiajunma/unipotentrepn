import CombUnipotent.LeviExtension.StableEvaluationKernel

/-! # Intertwining transports the P-relation through the surjective map v -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {Ω V U Z : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup U] [Module Ω U] [AddCommGroup Z] [Module Ω Z]

/-- Intertwining transports the P-relation through the surjective map v. -/
theorem laurent_evaluated_grading (v : V →ₗ[Ω] U) (P : Submodule Ω V) (T : End Ω V) (A : End Ω U) (a : Ω) (hv : Function.Surjective v) (hTA : ∀ x, v (T x) = A (v x)) (hP : ∀ x, T x - a • x ∈ P) : ∀ u, A u - a • u ∈ P.map v := by
  intro u
  obtain ⟨x, hx⟩ := hv u
  refine ⟨T x - a • x, hP x, ?_⟩
  rw [map_sub, map_smul, hTA, hx]

end BMSZ.Theory.LeviExtension.Effective
