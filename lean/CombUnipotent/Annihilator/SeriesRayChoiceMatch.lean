import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayChoiceSlots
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

/-- Every leading term in the row identifies the signed position set. -/
theorem ray_choice_match
    (a₀ : ι → ℕ)
    (b : ι → ℝ)
    (m d : Λ → Fin n → ℕ)
    (e : ∀ i, ι ≃ raySlots (raySize (m i) (d i)))
    (i : Λ)
    (p : rayChoice ι)
    (hp : p ∈ topAssignments (rayAxis a₀) (fun i ↦ rayChoices (m i) (d i) (e i) a₀ b) (fun i ↦ rayVector (m i) (d i) (e i)) i) :
    ∃ g : ↥(rayAxes (m i) (d i) (e i) p) ≃ signedSlots (m i), ∀ j, a₀ j.val = signedEntry (m i) (g j) := by
  unfold topAssignments at hp
  exact ray_choice_slots (m i) (d i) (e i) a₀ b p (Finset.mem_filter.mp hp).2

end BMSZ.Counting.Continuation.AV.Packet
