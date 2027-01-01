import CombUnipotent.Annihilator.SeriesRayPolynomial
import CombUnipotent.Annihilator.SeriesRayChoiceMem
import CombUnipotent.Annihilator.SeriesRayEventualGerm

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ}

/-- An individual ordered placement has the required germ of real functions. -/
theorem ray_term_germ (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ)
    (b : ι → ℝ)
    (c : ℂ)
    (s : ι → Bool)
    (p : rayChoice ι)
    (hp : p ∈ rayChoices m l e A b) :
    ∀ᶠ t in atTop, rayFactors (raySize m l) (rayPlace m l e p) p.2 s =ᶠ[𝓝 (axisPath (rayAxis A) b t)] rayModeSum (raySize m l) (rayPlace m l e p) p.2 s := by
  exact ray_eventual_germ (raySize m l) (rayPlace m l e p) p.2 s (rayAxis A) b
    ((ray_choice_mem m l e A b p).mp hp)

end BMSZ.Counting.Continuation.AV.Packet
