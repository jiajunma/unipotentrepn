import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- Two positions of one block use distinct axes. -/
theorem ray_slots_distinct (k : β → ℕ) (e : ι ≃ raySlots k)
    (z : β) : Function.Injective (rayIndex k e z) := by
  intro i j h
  have h' : (⟨z, i⟩ : raySlots k) = ⟨z, j⟩ := e.symm.injective h
  exact eq_of_heq (Sigma.mk.inj h').2

end BMSZ.Counting.Continuation.AV.Packet
