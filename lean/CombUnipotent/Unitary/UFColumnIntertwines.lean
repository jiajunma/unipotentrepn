import CombUnipotent.Unitary.UFColumnEval
import CombUnipotent.Unitary.UFColumnCancel
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A fixed operator intertwines at every group element. -/
theorem columnConjugation_intertwines (r : K →* Module.End ℂ V) (τ : K →* Module.End ℂ Z) (A : Z →ₗ[ℂ] V) (hf : ∀ k : K, columnConjugation r τ k A = A) (k : K) (x : Z) :
    A (τ k x) = r k (A x) := by
  have h := congrArg (fun B : Z →ₗ[ℂ] V => B (τ k x)) (hf k).symm
  rw [columnConjugation_apply, (column_action_cancel τ k x).1] at h
  exact h

end BMSZ.Theory.Paper.JAMS
