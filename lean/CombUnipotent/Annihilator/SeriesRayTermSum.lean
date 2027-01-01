import CombUnipotent.Annihilator.SeriesRayPolynomial
import CombUnipotent.Annihilator.SeriesRayTermCast

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ}

/-- Reassemble the alternating expansion at one placement. -/
theorem ray_term_sum (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l)) (c : ℂ) (s : ι → Bool)
    (p : rayChoice ι) (u : ι → ℝ) :
    (∑ π : rayMode (raySize m l),
      rayAtom (rayTermVector m l e (p, π))
        (rayTermCoeff m l e c s (p, π)) u) =
      rayScalar m l e c p s *
        ((rayModeSum (raySize m l) (rayPlace m l e p) p.2 s u : ℝ) : ℂ) := by
  simp only [rayModeSum, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr ?_ ?_
  · ext π
    simp
  · intro π hπ
    exact ray_term_cast m l e c s p π u

end BMSZ.Counting.Continuation.AV.Packet
