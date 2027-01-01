import CombUnipotent.Annihilator.SeriesRayPolynomial
import CombUnipotent.Annihilator.SeriesRayTestCommon
import CombUnipotent.Annihilator.SeriesRayTermMultiplier

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ}

/-- Every term of the polynomial has the same differential multiplier. -/
theorem ray_test_polynomial
    (ls : List ℂ)
    (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ)
    (b : ι → ℝ)
    (c : ℂ)
    (s : ι → Bool)
    (hn : ∀ i, A i = rayHeight (raySize m l) (e i))
    (u : ι → ℝ) :
    rayTest ls (rayPolynomial m l e A b c s) u = rayMultiplier ls A * rayPolynomial m l e A b c s u := by
  unfold rayPolynomial
  exact ray_test_common ls (rayTermSet m l e A b) (rayTermVector m l e)
    (rayTermCoeff m l e c s) (rayMultiplier ls A)
    (fun q _ ↦ ray_term_multiplier ls m l e A hn q) u

end BMSZ.Counting.Continuation.AV.Packet
