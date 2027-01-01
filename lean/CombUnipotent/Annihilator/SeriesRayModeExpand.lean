import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayModeBlock
import CombUnipotent.Annihilator.SeriesRayModes

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000
variable {n : ℕ}
set_option synthInstance.maxHeartbeats 220000

/-- A product of determinants expands over the dependent family of permutations. -/
theorem ray_mode_expand
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (s : ι → Bool)
    (u : ι → ℝ)
    (h : ∀ z, Antitone (rayArguments k e δ u z)) :
    rayFactors k e δ s u = ∑ π : rayMode k, ∏ z, rayModeSign (raySigns k e s z) (π z) * Real.exp (rayPairing (rayFrequency (π z)) (rayArguments k e δ u z)) := by
  unfold rayFactors
  calc
    _ = ∏ z, ∑ π : Equiv.Perm (Fin (k z + 1)),
          rayModeSign (raySigns k e s z) π *
            Real.exp (rayPairing (rayFrequency π) (rayArguments k e δ u z)) := by
      apply Finset.prod_congr rfl
      intro z _
      exact ray_mode_block _ _ (h z)
    _ = _ :=
      Fintype.prod_sum (fun z (π : Equiv.Perm (Fin (k z + 1))) ↦
        rayModeSign (raySigns k e s z) π *
          Real.exp (rayPairing (rayFrequency π) (rayArguments k e δ u z)))

end BMSZ.Counting.Continuation.AV.Packet
