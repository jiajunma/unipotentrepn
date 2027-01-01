import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
open Filter Topology
variable {ι τ σ θ : Type} [Fintype ι]

/-- Take the simultaneous limit of the finite relation. -/
theorem limit_sum (l : Filter θ) (φ : ι → τ → ℂ) (d : ι → ℂ) (b : ι → ℂ) (q : θ → τ) (hq : ∀ i, Tendsto (fun y ↦ φ i (q y)) l (𝓝 (b i))) : Tendsto (fun y ↦ ∑ i, d i * φ i (q y)) l (𝓝 (∑ i, d i * b i)) := by
  simpa using (tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ ↦ (hq i).const_mul (d i)))

end BMSZ.Counting.Continuation.AV.Packet
