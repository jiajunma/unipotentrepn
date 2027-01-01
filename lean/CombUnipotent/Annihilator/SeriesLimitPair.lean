import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesLimitIndependent
import CombUnipotent.Annihilator.SeriesOrderedPair

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
open Filter Topology
variable {ι τ σ θ : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}

/-- Independence of residual functions from their ordered operator limits. -/
theorem limit_pair (l : Filter θ)
    [l.NeBot]
    (φ : ι → τ → ℂ)
    (X : ι → HCModule S)
    (hs : ∀ i, (X i).Simple)
    (hd : ∀ i j, (X i).Equivalent (X j) → i = j)
    (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i)
    (hp : ∀ i x, p i (u i x) = x)
    (hn : ∀ i, Nontrivial (W i))
    (hL : ∀ t, ∃ q : θ → τ, ∀ i, Tendsto (fun y ↦ φ i (q y)) l (𝓝 (orderedTrace X u p i t))) :
    LinearIndependent ℂ φ := by
  exact limit_independent l φ (orderedTrace X u p) hL (ordered_pair X hs hd u p hp hn)

end BMSZ.Counting.Continuation.AV.Packet
