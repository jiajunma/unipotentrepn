import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
open Filter Topology
variable {ι τ σ θ : Type} [Fintype ι]

/-- A relation vanishes at every test. -/
theorem limit_eval (φ : ι → τ → ℂ) (d : ι → ℂ) (h : (∑ i, d i • φ i) = 0) (x : τ) : (∑ i, d i * φ i x) = 0 := by
  simpa [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using congrFun h x

end BMSZ.Counting.Continuation.AV.Packet
