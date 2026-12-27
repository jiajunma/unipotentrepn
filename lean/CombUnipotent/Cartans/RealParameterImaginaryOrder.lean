import CombUnipotent.Cartans.RealParameterCompactOrder

/-! # The product over positive imaginary roots in a transported chamber -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands.Chamber
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Roots OAI.Saxl
variable {m n : ℕ}

variable {t s r : ℕ} {A : Type} (o : Axis t s r A ≃ Fin n) (q : SignedPerm (Axis t s r A))
  (g : N t s r A)

def axisProduct := ∏ i : Fin (s+r), sign (unitSign q (slot i))

theorem axis_move :
    axisProduct (realIncl g*q) = parity (compactMove g) * axisProduct q := by
  rw [axisProduct, ← Equiv.prod_comp (compactMove g).π, axisProduct, parity_apply,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [slot_move,product_sign,sign_mul,sign_image]
  have he : (realIncl g).ε (slot i) = (compactMove g).ε i := by
    change (realIncl g).ε (plane (finSumFinEquiv.symm i)) =
      (blocks (g.1.2,g.2)).ε (finSumFinEquiv.symm i)
    cases finSumFinEquiv.symm i <;> rfl
  rw [he]

def pairProduct := ∏ i : Fin t, sign (paired o q i)

theorem pair_move :
    pairProduct o (realIncl g*q) = eta g.1.1.1 * pairProduct o q := by
  rw [pairProduct, ← Equiv.prod_comp (onPairs _ g.1.1.1), pairProduct, eta_apply,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pair_index g.1.1.1 (i,false), paired_left, sign_mul, sign_image]
  rfl

def orientation (axial : Bool) :=
  pairProduct o q * (longProduct o q * if axial then axisProduct q else 1)

theorem orientation_sq (axial : Bool) : orientation o q axial * orientation o q axial = 1 := by
  have hp : pairProduct o q * pairProduct o q = 1 := by
    simp [pairProduct, ← prod_mul_distrib,sign_sq]
  have ha : axisProduct q * axisProduct q = 1 := by
    simp [axisProduct, ← prod_mul_distrib,sign_sq]
  rw [orientation,long_eq,mul_mul_mul_comm,hp,one_mul,mul_mul_mul_comm,ordinary_sq,one_mul]
  cases axial <;> simp [ha]

theorem orientation_move (axial : Bool) :
    orientation o (realIncl g*q) axial =
      CartanD.sign _ _ _ _ axial g * orientation o q axial := by
  rw [orientation,orientation,pair_move,long_move,axis_move]
  cases axial
  · rw [CartanD.sign_D,CartanD.signD,eta_apply]
    simp only [Bool.false_eq_true,↓reduceIte,mul_one,compactMove]
    ring
  · rw [CartanD.sign_quat,imaginary,compactB,eta_apply]
    simp only [↓reduceIte,compactMove,parity_apply]
    ring

end BMSZ.Counting.CartanB.Langlands.Chamber
