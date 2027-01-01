import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayFamily
import CombUnipotent.Annihilator.SeriesSpectrumSelect
import CombUnipotent.Annihilator.SeriesRayValues

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]
variable {n : ℕ}

/-- Full trace expansion with the signed positions of its leading terms. -/
theorem ray_spectrum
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
    (a₀ : ι → ℕ)
    (m : Λ → Fin n → ℕ)
    (q : Λ → κ → ℕ)
    (c₀ : Λ → ℂ)
    (hu : ∀ i, ((topAssignments a u x i)).Nonempty)
    (hc₀ : ∀ i, c₀ i ≠ 0)
    (hq : ∀ i k, k ∈ (topAssignments a u x i) → 0 < q i k)
    (hw : ∀ i k, k ∈ (topAssignments a u x i) → w i k = c₀ i * (q i k : ℂ))
    (hslots : ∀ i k, k ∈ (topAssignments a u x i) → ∃ e : ↥(F i k) ≃ signedSlots (m i), ∀ x : ↥(F i k), a₀ x.val = signedEntry (m i) (e x))
    (hd : ∀ i j, m i = m j → r i = r j → i = j)
    (hi : LinearIndependent ℂ χ) :
    LinearIndependent ℂ X := by
  obtain ⟨B, hsep, hn⟩ := spectrum_select a₀ m (topAssignments a u x) F w q c₀ hu hc₀ hq hw hslots
  exact ray_family X a b r χ u x v c w F T he hc ha hf m B hd hsep hn hi

end BMSZ.Counting.Continuation.AV.Packet
