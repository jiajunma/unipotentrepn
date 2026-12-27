import CombUnipotent.Cartans.RealMatrixQReal

/-! # Which of the signed bad-block polarizations has a real representative -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.QuaternionOrientation
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Sum Standard
open Orbit.Orientation (top gram anti flag_unit)
variable {n : ℕ}

variable {t : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)} (p : Standard.Position C H (Chart.quatOrth t 0))

open Orbit

theorem turn_sq (t k : ℕ) : turn t k * turn t k = 1 := by
  rw [turn,← map_mul]
  change Roots.blocks (alternate (Fin t) * alternate (Fin t),1 * 1) = _
  rw [alternate_sq,one_mul]
  exact map_one _

theorem turn_parity (t k : ℕ) : parity (turn t k) = (-1:ℂ)^t := by
  change parity (Roots.blocks (alternate (Fin t),1)) = _
  rw [parity_apply,Fintype.prod_sum_type]
  change parity (alternate (Fin t)) * parity (1 : SignedPerm _) = _
  rw [alternate_parity,map_one,mul_one,Fintype.card_fin]

/-- Encode signs specified in sum coordinates as a chart relative to the
preferred difference-coordinate basis. -/
def signed (x : Doubled (Fin t) → ℤ) : SignedPerm (X t 0) :=
  turn t 0 * Roots.blocks (signOf x,1)

theorem signed_parity (x : Doubled (Fin t) → ℤ) :
    parity (signed x) = (branch (2*t) (negatives x)).eigen := by
  rw [signed,map_mul,turn_parity,branch_sign,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  congr 1
  rw [parity_apply,Fintype.prod_sum_type]
  change parity (signOf x) * parity (1 : SignedPerm _) = _
  rw [sign_parity,map_one,mul_one]

variable [FiniteDimensional ℂ V]

theorem real_branch (x : Doubled (Fin t) → ℤ) :
    Realized C (lagrangian p (signed x)) ↔ branch (2*t) (negatives x) = .I := by
  rw [real_iff,signed_parity]
  cases branch (2*t) (negatives x) <;> norm_num [Branch.eigen]

theorem count_real {xs : DualPart} {z : Orbit.Signs} (h : DualOrbit xs (root .Dstar))
    (hz : Form xs .Dstar z) (he : Exceptional xs .Dstar) (ht : nb xs .Dstar = 2*t)
    (x : Doubled (Fin t) → ℤ) :
    count xs .Dstar z (branch (nb xs .Dstar) (negatives x)) =
      if Realized C (lagrangian p (signed x)) then 1 else 0 := by
  rw [ht,exceptional_count h hz he]
  simp only [real_branch]

end BMSZ.Counting.RealMatrix.QuaternionOrientation
