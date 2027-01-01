import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesLimitRelation

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
open Filter Topology
variable {ι τ σ θ : Type} [Fintype ι]

/-- Independent limits imply independent original functions. -/
theorem limit_independent (l : Filter θ)
    [l.NeBot]
    (φ : ι → τ → ℂ)
    (ψ : ι → σ → ℂ)
    (hL : ∀ t, ∃ q : θ → τ, ∀ i, Tendsto (fun y ↦ φ i (q y)) l (𝓝 (ψ i t)))
    (hi : LinearIndependent ℂ ψ) :
    LinearIndependent ℂ φ := by
  apply Fintype.linearIndependent_iff.mpr
  intro d h
  exact (Fintype.linearIndependent_iff.mp hi) d (limit_relation l φ ψ hL d h)

end BMSZ.Counting.Continuation.AV.Packet
