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

/-- One mode with its inducing sign and residual coefficient. -/
theorem ray_term_cast (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l)) (c : ℂ) (s : ι → Bool)
    (p : rayChoice ι) (π : rayMode (raySize m l)) (u : ι → ℝ) :
    rayAtom (rayTermVector m l e (p, π)) (rayTermCoeff m l e c s (p, π)) u =
      rayScalar m l e c p s *
        (((rayModeCoefficient (raySize m l) (rayPlace m l e p) s π *
          Real.exp (rayPairing
            (rayPlaced (raySize m l) (rayPlace m l e p) p.2 π) u) : ℝ)) : ℂ) := by
  simp only [rayAtom, rayTermVector, rayTermCoeff, Complex.ofReal_mul, mul_assoc]

end BMSZ.Counting.Continuation.AV.Packet
