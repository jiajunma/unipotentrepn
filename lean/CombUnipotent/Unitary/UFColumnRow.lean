import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Evaluation of the finite row is the bilinear pairing. -/
theorem matrixRow_eval [Fintype I] (a : I → ℂ) (v : I → ℂ) :
    matrixRow a v = ∑ i : I, a i * v i := by
  simp only [matrixRow, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

end BMSZ.Theory.Paper.JAMS
