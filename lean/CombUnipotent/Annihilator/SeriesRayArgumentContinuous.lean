import CombUnipotent.Annihilator.SeriesRayOperators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Each block argument is continuous in the logarithms. -/
theorem ray_argument_continuous
    (k : β → ℕ) (e : ι ≃ raySlots k) (δ : ι → Bool)
    (z : β) (j : Fin (k z + 1)) :
    Continuous (fun u : ι → ℝ ↦ rayArguments k e δ u z j) := by
  unfold rayArguments
  exact continuous_const.mul (continuous_apply (rayIndex k e z j))

end BMSZ.Counting.Continuation.AV.Packet
