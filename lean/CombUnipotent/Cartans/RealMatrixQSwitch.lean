import CombUnipotent.Cartans.RealMatrixQPfaffian

/-! # Testing an orientation switch by a concrete signed coordinate change -/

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

variable {x y : Doubled (Fin t) → ℤ} (w : SignedPerm (Doubled (Fin t)))
  (hw : ∀ i, (y (w.π i) : ℂ) = w.ε i * x i) (hn : ∀ i, x i ≠ 0)

include hw in
theorem abs_match : positiveProduct y = positiveProduct x := by
  rw [positiveProduct,← Equiv.prod_comp w.π,positiveProduct]
  apply prod_congr rfl
  intro i _
  have he := hw i
  rcases w.signs i with h|h
  · rw [h,one_mul] at he
    rw [Int.cast_injective (α := ℂ) he]
  · rw [h,neg_one_mul,← Int.cast_neg] at he
    rw [Int.cast_injective (α := ℂ) he,Int.natAbs_neg]

include hw hn in
theorem branch_move :
    (branch (2*t) (negatives y)).eigen = parity w * (branch (2*t) (negatives x)).eigen := by
  have he := weight_product w hw
  rw [accounting,accounting,abs_match w hw,← mul_assoc (parity w)] at he
  exact mul_right_cancel₀ (mul_ne_zero (by simp) (positive_ne hn)) he

include hw hn in
theorem switch_iff :
    branch (2*t) (negatives y) ≠ branch (2*t) (negatives x) ↔ parity w = -1 := by
  have he := branch_move w hw hn
  generalize branch (2*t) (negatives y) = a at he ⊢
  generalize branch (2*t) (negatives x) = b at he ⊢
  rcases mul_self_eq_one_iff.mp (parity_sq w) with hs|hs <;>
    cases a <;> cases b <;> norm_num [Branch.eigen,hs] at he <;> norm_num [hs]

end BMSZ.Counting.RealMatrix.QuaternionOrientation
