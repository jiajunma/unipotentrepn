import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayDeep
import CombUnipotent.Annihilator.SeriesRayLeading
import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]

/-- Extract the sign polynomial of the leading assignments. -/
theorem ray_sign
    (a b : ι → ℝ)
    (u : Finset κ)
    (x : κ → ι → ℝ)
    (v : κ → (ι → Bool) → ℝ → ℂ)
    (c : κ → (ι → Bool) → ℂ)
    (w : κ → ℂ)
    (F : κ → Finset ι)
    (l : ℂ)
    (f : (ι → Bool) → ℝ → ℂ)
    (he : ∀ k ∈ u, (∑ i, (x k i) ^ 2) = (∑ i, (a i) ^ 2))
    (hc : ∀ k ∈ u, ∀ s, Tendsto (v k s) atTop (𝓝 (c k s)))
    (ha : ∀ k ∈ u, x k = a → ∀ s, c k s = w k * cubeWord (F k) s)
    (hf : ∀ s, ∀ᶠ t in atTop, f s t = l * (∑ k ∈ u, v k s t * ((Real.exp (axisLog a b (x k) t) : ℝ) : ℂ)))
    (s : ι → Bool) :
    Tendsto (fun t ↦ ((Real.exp (-axisLog a b a t) : ℝ) : ℂ) * f s t) atTop (𝓝 (l * (∑ k ∈ (u.filter (fun k ↦ x k = a)), w k * cubeWord (F k) s))) := by
  have h := ray_deep a b u x (fun k ↦ v k s) (fun k ↦ c k s) he
    (fun k hk ↦ hc k hk s) l (f s) (hf s)
  rw [ray_leading a u x w F s c (fun k hk heq ↦ ha k hk heq s)] at h
  exact h

end BMSZ.Counting.Continuation.AV.Packet
