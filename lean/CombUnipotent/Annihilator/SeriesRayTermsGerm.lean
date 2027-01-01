import CombUnipotent.Annihilator.SeriesRayPolynomial
import CombUnipotent.Annihilator.SeriesRayTermGerm

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ}

/-- A simultaneous germ identity for every ordered placement. -/
theorem ray_terms_germ (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ) (b : ι → ℝ) (c : ℂ) (s : ι → Bool) :
    ∀ᶠ t in atTop, ∀ p ∈ rayChoices m l e A b,
      rayFactors (raySize m l) (rayPlace m l e p) p.2 s =ᶠ[𝓝 (axisPath (rayAxis A) b t)]
        rayModeSum (raySize m l) (rayPlace m l e p) p.2 s := by
  apply (Filter.eventually_all_finset (rayChoices m l e A b)).mpr
  intro p hp
  exact ray_term_germ m l e A b c s p hp

end BMSZ.Counting.Continuation.AV.Packet
