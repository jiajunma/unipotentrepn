import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySpectrum
import CombUnipotent.Annihilator.SeriesRayChoiceNorm
import CombUnipotent.Annihilator.SeriesRayChoiceAmplitude
import CombUnipotent.Annihilator.SeriesRayChoiceSum
import CombUnipotent.Annihilator.SeriesRayChoiceFront
import CombUnipotent.Annihilator.SeriesRayChoiceMatch
import CombUnipotent.Annihilator.SeriesRayChoices

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
variable {Λ β τ V : Type} [AddCommGroup V] [Module ℂ V]

/-- Independence from the actual ordered sum of products of all linear blocks. -/
theorem ray_choice_spectrum
    [Fintype Λ]
    (X : Λ → V)
    (a₀ : ι → ℕ)
    (b : ι → ℝ)
    (r : Λ → β)
    (χ : β → τ → ℂ)
    (m d : Λ → Fin n → ℕ)
    (e : ∀ i, ι ≃ raySlots (raySize (m i) (d i)))
    (c₀ : Λ → ℂ)
    (T : τ → (ι → Bool) → ℝ → V →ₗ[ℂ] ℂ)
    (hn : ∀ i j, a₀ j = rayHeight (raySize (m i) (d i)) (e i j))
    (hc₀ : ∀ i, c₀ i ≠ 0)
    (ht : ∀ i y s, ∀ᶠ t in atTop, T y s t (X i) = χ (r i) y * raySeries (m i) (d i) (e i) a₀ b (c₀ i) s t)
    (hd : ∀ i j, m i = m j → r i = r j → i = j)
    (hi : LinearIndependent ℂ χ) :
    LinearIndependent ℂ X := by
  refine ray_spectrum X (rayAxis a₀) b r χ
    (fun i ↦ rayChoices (m i) (d i) (e i) a₀ b)
    (fun i ↦ rayVector (m i) (d i) (e i))
    (fun i ↦ rayAmplitude (m i) (d i) (e i) a₀ b (c₀ i))
    (fun i ↦ rayScalar (m i) (d i) (e i) (c₀ i))
    (fun i _ ↦ c₀ i)
    (fun i ↦ rayAxes (m i) (d i) (e i))
    T ?_ ?_ ?_ ?_ a₀ m (fun _ _ ↦ 1) c₀ ?_ hc₀ ?_ ?_ ?_ hd hi
  · intro i p hp
    exact ray_choice_norm (m i) (d i) (e i) a₀ b (hn i) p
  · intro i p hp s
    exact ray_choice_amplitude (m i) (d i) (e i) a₀ b (c₀ i) p hp s
  · intro i p hp hx s
    rfl
  · intro i y s
    filter_upwards [ht i y s] with t h
    rw [h, ray_choice_sum (m i) (d i) (e i) a₀ b (c₀ i) s t]
  · exact ray_choice_front a₀ b m d e hn
  · intro i p hp
    exact Nat.one_pos
  · intro i p hp
    simp
  · exact ray_choice_match a₀ b m d e

end BMSZ.Counting.Continuation.AV.Packet
