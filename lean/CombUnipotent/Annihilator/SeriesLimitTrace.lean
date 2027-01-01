import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesLimitDiagonal

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
open Filter Topology
variable {ι τ σ θ : Type} [Fintype ι]

/-- Convergence of the diagonal entries suffices for traces. -/
theorem limit_trace {U : Type} [AddCommGroup U] [Module ℂ U] {J : Type} [Fintype J] [DecidableEq J]
    (b : Basis J ℂ U)
    (l : Filter θ)
    (f : θ → Module.End ℂ U) (g : Module.End ℂ U)
    (h : ∀ j, Tendsto (fun y ↦ b.repr (f y (b j)) j) l (𝓝 (b.repr (g (b j)) j))) :
    Tendsto (fun y ↦ LinearMap.trace ℂ U (f y)) l (𝓝 (LinearMap.trace ℂ U g)) := by
  simp only [limit_diagonal b]
  exact tendsto_finsetSum _ (fun i _ => h i)

end BMSZ.Counting.Continuation.AV.Packet
