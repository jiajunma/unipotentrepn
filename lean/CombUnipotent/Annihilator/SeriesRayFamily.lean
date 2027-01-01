import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayColumns
import CombUnipotent.Annihilator.SeriesRayRow
import CombUnipotent.Annihilator.SeriesRayValues

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]
variable {n : ℕ}

/-- Two-label separation from a simultaneous chamber expansion. -/
theorem ray_family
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
    (p : Λ → Δ)
    (A : Λ → Finset ι)
    (hd : ∀ i j, p i = p j → r i = r j → i = j)
    (hs : ∀ i j k, k ∈ (topAssignments a u x) j → A i = F j k → p i = p j)
    (hn : ∀ i, probeWeight (A i) ((topAssignments a u x) i) (F i) (w i) ≠ 0)
    (hi : LinearIndependent ℂ χ) :
    LinearIndependent ℂ X := by
  exact ray_columns X a b r χ u x v c w F T he hc ha hf
    (ray_row r χ (topAssignments a u x) F w p A hd hs hn hi)

end BMSZ.Counting.Continuation.AV.Packet
