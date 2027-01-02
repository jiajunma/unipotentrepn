import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.Unitary.UFContractMatrix

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The finite matrix power has the operator trace in the defining space. -/
theorem frequency_contract_trace (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) (ξ : ι → ℝ) (r : ℕ) :
    Matrix.trace ((∑ i, (ξ i : ℂ) • LinearMap.toMatrix e e (dualAxis S.sig a i).val) ^ r) =
      LinearMap.trace ℂ S.V ((raised S.sig a ξ).val ^ r) := by
  rw [← frequency_contract_matrix S a e ξ]
  rw [LinearMap.toMatrix_pow]
  rw [LinearMap.trace_eq_matrix_trace ℂ e ((raised S.sig a ξ).val ^ r)]

end BMSZ.Theory.Paper.JAMS
