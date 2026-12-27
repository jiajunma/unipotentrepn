import CombUnipotent.Cartans.RealMatrixQBranch

/-! # The precise Pfaffian coordinate and its change under reorientation -/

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

variable {I : Type} [Fintype I]

/-- Coordinates are stored as twice the half-neutral weights. -/
def product (x : I → ℤ) := ∏ i, (x i : ℂ) / 2

def positiveProduct (x : I → ℤ) := ∏ i, ((x i).natAbs : ℂ) / 2

theorem product_sign (x : I → ℤ) :
    product x = parity (signOf x) * positiveProduct x := by
  rw [product,positiveProduct,parity_apply,← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by rw [sign_weight x i,mul_div_assoc]

theorem positive_ne {x : I → ℤ} (hn : ∀ i, x i ≠ 0) : positiveProduct x ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ ↦ by simp [hn i]

theorem weight_product {x y : I → ℤ} (w : SignedPerm I)
    (hw : ∀ i, (y (w.π i) : ℂ) = w.ε i * x i) :
    product y = parity w * product x := by
  rw [product,← Equiv.prod_comp w.π,product,parity_apply,← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by rw [hw,mul_div_assoc]

variable (x : Doubled (Fin t) → ℤ)

theorem accounting :
    product x = (branch (2*t) (negatives x)).eigen * ((-1:ℂ)^t * positiveProduct x) := by
  rw [product_sign,sign_parity,branch_sign,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    mul_comm ((-1:ℂ)^t),mul_assoc,← mul_assoc ((-1:ℂ)^t),← mul_pow]
  simp

theorem pfaffian_iff [FiniteDimensional ℂ V] (hn : ∀ i, x i ≠ 0) :
    Realized C (lagrangian p (signed x)) ↔
      product x = (-1:ℂ)^t * positiveProduct x := by
  have ha := positive_ne hn
  rw [real_branch,accounting]
  cases branch (2*t) (negatives x) <;> simp [Branch.eigen,neg_eq_self,ha]

end BMSZ.Counting.RealMatrix.QuaternionOrientation
