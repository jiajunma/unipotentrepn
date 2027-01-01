import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
open Filter Topology
variable {ι τ σ θ : Type} [Fintype ι]

/-- Trace in diagonal coordinates. -/
theorem limit_diagonal {U : Type} [AddCommGroup U] [Module ℂ U] {J : Type} [Fintype J] [DecidableEq J] (b : Basis J ℂ U) (a : Module.End ℂ U) : LinearMap.trace ℂ U a = ∑ j, b.repr (a (b j)) j := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]

end BMSZ.Counting.Continuation.AV.Packet
