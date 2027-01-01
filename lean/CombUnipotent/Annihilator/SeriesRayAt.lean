import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySign
import CombUnipotent.Annihilator.SeriesRayValues

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]
variable {n : ℕ}

/-- Convergence of one normalized trace to its leading row. -/
theorem ray_at
    (X : Λ → V)
    (a b : ι → ℝ)
    (r : Λ → β)
    (χ : β → τ → ℂ)
    (u : Λ → Finset κ)
    (x : Λ → κ → ι → ℝ)
    (v : Λ → κ → (ι → Bool) → ℝ → ℂ)
    (c : Λ → κ → (ι → Bool) → ℂ)
    (w : Λ → κ → ℂ)
    (F : Λ → κ → Finset ι)
    (T : τ → (ι → Bool) → ℝ → V →ₗ[ℂ] ℂ)
    (he : ∀ i k, k ∈ u i → (∑ j, (x i k j) ^ 2) = (∑ j, (a j) ^ 2))
    (hc : ∀ i k, k ∈ u i → ∀ s, Tendsto (v i k s) atTop (𝓝 (c i k s)))
    (ha : ∀ i k, k ∈ u i → x i k = a → ∀ s, c i k s = w i k * cubeWord (F i k) s)
    (hf : ∀ i y s, ∀ᶠ t in atTop, T y s t (X i) = χ (r i) y *
      (∑ k ∈ u i, v i k s t * ((Real.exp (axisLog a b (x i k) t) : ℝ) : ℂ)))
    (i : Λ)
    (z : τ × (ι → Bool)) :
    Tendsto (fun t ↦ ((Real.exp (-axisLog a b a t) : ℝ) : ℂ) * T z.1 z.2 t (X i)) atTop (𝓝 ((topRow r χ (topAssignments a u x) F w) i z)) := by
  simpa only [topRow, topAssignments] using
    ray_sign a b (u i) (x i) (v i) (c i) (w i) (F i) (χ (r i) z.1)
      (fun s t ↦ T z.1 s t (X i)) (he i) (hc i) (ha i) (hf i z.1) z.2

end BMSZ.Counting.Continuation.AV.Packet
