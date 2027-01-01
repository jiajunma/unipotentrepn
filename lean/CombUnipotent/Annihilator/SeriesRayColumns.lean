import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayReflect
import CombUnipotent.Annihilator.SeriesRayAt
import CombUnipotent.Annihilator.SeriesRayValues

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]
variable {n : ℕ}

/-- Independence follows from the full eventual expansion. -/
theorem ray_columns
    [Fintype Λ]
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
    (hY : LinearIndependent ℂ (topRow r χ (topAssignments a u x) F w)) :
    LinearIndependent ℂ X := by
  refine ray_reflect X (topRow r χ (topAssignments a u x) F w)
    (fun (z : τ × (ι → Bool)) (t : ℝ) ↦
      ((Real.exp (-axisLog a b a t) : ℝ) : ℂ) • T z.1 z.2 t) ?_ hY
  intro i z
  simpa using ray_at X a b r χ u x v c w F T he hc ha hf i z

end BMSZ.Counting.Continuation.AV.Packet
