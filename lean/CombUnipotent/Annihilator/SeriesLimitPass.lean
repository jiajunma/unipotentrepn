import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesLimitSum
import CombUnipotent.Annihilator.SeriesLimitZero

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
open Filter Topology
variable {ι τ σ θ : Type} [Fintype ι]

/-- A relation passes to every simultaneous limit. -/
theorem limit_pass (l : Filter θ) [l.NeBot] (φ : ι → τ → ℂ) (d : ι → ℂ) (h : (∑ i, d i • φ i) = 0) (b : ι → ℂ) (q : θ → τ) (hq : ∀ i, Tendsto (fun y ↦ φ i (q y)) l (𝓝 (b i))) : (∑ i, d i * b i) = 0 := by
  exact tendsto_nhds_unique (limit_sum l φ d b q hq) (limit_zero l φ d h q)

end BMSZ.Counting.Continuation.AV.Packet
