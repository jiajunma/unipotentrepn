import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesLimitRead

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
open Filter Topology
variable {ι τ σ θ : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}

/-- The diagonal limits give the ordered trace limit. -/
theorem limit_approximate (l : Filter θ)
    (φ : ι → τ → ℂ)
    (X : ι → HCModule S)
    (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i)
    (hD : ∀ t : D.U × S.K.G, ∃ (q : θ → τ) (a : ∀ i, θ → Module.End ℂ (W i)),
      (∀ i y, φ i (q y) = LinearMap.trace ℂ (W i) (a i y)) ∧
      ∀ i j, Tendsto (fun y ↦ (finBasis ℂ (W i)).repr (a i y (finBasis ℂ (W i) j)) j) l
        (𝓝 ((finBasis ℂ (W i)).repr (p i ((orderedTuple X t i) (u i (finBasis ℂ (W i) j)))) j))) :
    ∀ t, ∃ q : θ → τ, ∀ i, Tendsto (fun y ↦ φ i (q y)) l (𝓝 (orderedTrace X u p i t)) := by
  intro t
  obtain ⟨q, a, hφ, ha⟩ := hD t
  refine ⟨q, fun i ↦ ?_⟩
  simpa [orderedTrace, tupleTrace] using
    (limit_read (finBasis ℂ (W i)) l (a i)
      ((p i).comp ((orderedTuple X t i).comp (u i))) (ha i)
      (fun y ↦ φ i (q y)) (hφ i))

end BMSZ.Counting.Continuation.AV.Packet
