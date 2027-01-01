import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesLimitPass

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
open Filter Topology
variable {ι τ σ θ : Type} [Fintype ι]

/-- Approximating every test transfers the relation. -/
theorem limit_relation
    (l : Filter θ) [l.NeBot]
    (φ : ι → τ → ℂ) (ψ : ι → σ → ℂ)
    (hL : ∀ t, ∃ q : θ → τ, ∀ i, Tendsto (fun y ↦ φ i (q y)) l (𝓝 (ψ i t)))
    (d : ι → ℂ) (h : (∑ i, d i • φ i) = 0) :
    (∑ i, d i • ψ i) = 0 := by
  funext t
  obtain ⟨q, hq⟩ := hL t
  have hsum := limit_pass l φ d h (fun i ↦ ψ i t) q hq
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using hsum

end BMSZ.Counting.Continuation.AV.Packet
