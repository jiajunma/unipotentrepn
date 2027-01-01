import CombUnipotent.Annihilator.SeriesRayPolynomial

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ}

/-- Group the terms of the polynomial by ordered assignments. -/
theorem ray_term_split
    (m l : Fin n → ℕ) (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ) (b : ι → ℝ) (c : ℂ) (s : ι → Bool)
    (u : ι → ℝ) :
    rayPolynomial m l e A b c s u =
      ∑ p ∈ rayChoices m l e A b, ∑ π : rayMode (raySize m l),
        rayAtom (rayTermVector m l e (p, π)) (rayTermCoeff m l e c s (p, π)) u := by
  simp only [rayPolynomial, rayExpSum, rayTermSet, Finset.sum_product]

end BMSZ.Counting.Continuation.AV.Packet
