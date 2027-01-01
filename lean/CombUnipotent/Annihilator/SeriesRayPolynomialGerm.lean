import CombUnipotent.Annihilator.SeriesRayPolynomial
import CombUnipotent.Annihilator.SeriesRayTermsGerm
import CombUnipotent.Annihilator.SeriesRayPolynomialValue

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ}

/-- The entire product sum agrees with its exponential polynomial near each sufficiently deep point. -/
theorem ray_polynomial_germ
    (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ)
    (b : ι → ℝ)
    (c : ℂ)
    (s : ι → Bool) :
    ∀ᶠ t in atTop, rayTrace m l e A b c s =ᶠ[𝓝 (axisPath (rayAxis A) b t)] rayPolynomial m l e A b c s := by
  apply (ray_terms_germ m l e A b c s).mono
  intro t ht
  have hs : ∀ᶠ u in 𝓝 (axisPath (rayAxis A) b t),
      ∀ p ∈ rayChoices m l e A b,
        rayFactors (raySize m l) (rayPlace m l e p) p.2 s u =
          rayModeSum (raySize m l) (rayPlace m l e p) p.2 s u := by
    exact (Filter.eventually_all_finset (rayChoices m l e A b)).mpr ht
  apply hs.mono
  intro u hu
  rw [ray_polynomial_value]
  unfold rayTrace
  apply Finset.sum_congr rfl
  intro p hp
  rw [hu p hp]

end BMSZ.Counting.Continuation.AV.Packet
