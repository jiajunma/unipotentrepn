import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesLimitPair
import CombUnipotent.Annihilator.SeriesLimitApproximate

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
open Filter Topology
variable {ι τ σ θ : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}

/-- Residual independence from convergence on window bases. -/
theorem limit_coordinates (l : Filter θ)
    [l.NeBot]
    (φ : ι → τ → ℂ)
    (X : ι → HCModule S)
    (hs : ∀ i, (X i).Simple)
    (hd : ∀ i j, (X i).Equivalent (X j) → i = j)
    (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i)
    (hp : ∀ i x, p i (u i x) = x)
    (hn : ∀ i, Nontrivial (W i))
    (hD : ∀ t : D.U × S.K.G, ∃ (q : θ → τ) (a : ∀ i, θ → Module.End ℂ (W i)),
      (∀ i y, φ i (q y) = LinearMap.trace ℂ (W i) (a i y)) ∧
      ∀ i j, Tendsto (fun y ↦ (finBasis ℂ (W i)).repr (a i y (finBasis ℂ (W i) j)) j) l
        (𝓝 ((finBasis ℂ (W i)).repr (p i ((orderedTuple X t i) (u i (finBasis ℂ (W i) j)))) j))) :
    LinearIndependent ℂ φ := by
  exact limit_pair l φ X hs hd u p hp hn (limit_approximate l φ X u p hD)

end BMSZ.Counting.Continuation.AV.Packet
