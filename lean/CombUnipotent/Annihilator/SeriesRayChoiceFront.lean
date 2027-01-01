import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayChoiceTop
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

/-- There is at least one leading term in every row. -/
theorem ray_choice_front
    (a₀ : ι → ℕ)
    (b : ι → ℝ)
    (m d : Λ → Fin n → ℕ)
    (e : ∀ i, ι ≃ raySlots (raySize (m i) (d i)))
    (hn : ∀ i j, a₀ j = rayHeight (raySize (m i) (d i)) (e i j))
    (i : Λ) :
    (topAssignments (rayAxis a₀) (fun i ↦ rayChoices (m i) (d i) (e i) a₀ b) (fun i ↦ rayVector (m i) (d i) (e i)) i).Nonempty := by
  obtain ⟨p, hp, hx⟩ := ray_choice_top (m i) (d i) (e i) a₀ b (hn i)
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, hx⟩⟩

end BMSZ.Counting.Continuation.AV.Packet
