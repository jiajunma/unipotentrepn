import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesLimitTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
open Filter Topology
variable {ι τ σ θ : Type} [Fintype ι]

/-- An operator trace formula at the test points gives the scalar limit. -/
theorem limit_read {U : Type} [AddCommGroup U] [Module ℂ U] {J : Type} [Fintype J] [DecidableEq J]
    (b : Basis J ℂ U)
    (l : Filter θ)
    (f : θ → Module.End ℂ U) (g : Module.End ℂ U)
    (h : ∀ j, Tendsto (fun y ↦ b.repr (f y (b j)) j) l (𝓝 (b.repr (g (b j)) j)))
    (x : θ → ℂ) (hx : ∀ y, x y = LinearMap.trace ℂ U (f y)) :
    Tendsto x l (𝓝 (LinearMap.trace ℂ U g)) := by
  rw [funext hx]
  exact limit_trace b l f g h

end BMSZ.Counting.Continuation.AV.Packet
