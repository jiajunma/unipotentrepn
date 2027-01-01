import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesLimitEval

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
open Filter Topology
variable {ι τ σ θ : Type} [Fintype ι]

/-- A sum vanishing along every test has zero limit. -/
theorem limit_zero
    (l : Filter θ)
    (φ : ι → τ → ℂ)
    (d : ι → ℂ)
    (h : (∑ i, d i • φ i) = 0)
    (q : θ → τ) :
    Tendsto (fun y ↦ ∑ i, d i * φ i (q y)) l (𝓝 (0 : ℂ)) := by
  have heq : (fun y ↦ ∑ i, d i * φ i (q y)) = (fun _ ↦ (0 : ℂ)) := by
    funext y
    exact limit_eval φ d h (q y)
  rw [heq]
  exact tendsto_const_nhds

end BMSZ.Counting.Continuation.AV.Packet
