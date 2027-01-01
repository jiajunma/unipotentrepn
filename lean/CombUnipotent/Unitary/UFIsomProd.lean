import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Right multiplication reverses the order of the mixing operators. -/
theorem mixColumns_mul (M : Matrix I I ℂ) (N : Matrix I I ℂ) (x : I → V) (i : I) : mixColumns (M * N) x i = mixColumns N (mixColumns M x) i := by
  classical
  simp only [mixColumns, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum]
  calc
    ∑ j, ∑ k, (M j k * N k i) • x j
        = ∑ k, ∑ j, (M j k * N k i) • x j := Finset.sum_comm
    _ = ∑ k, ∑ j, N k i • (M j k • x j) := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro j hj
      rw [smul_smul, mul_comm]

end BMSZ.Theory.Paper.JAMS
