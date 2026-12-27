import CombUnipotent.Cartans.RealMatrixChamberReflection

/-! # Extra axial contributions for a terminal sum in a half-integral block -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands.Chamber
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Roots OAI.Saxl
variable {m n : ℕ}

open RootTest
variable {t s r : ℕ} {A : Type}
  (o : Axis t s r A ≃ Fin n) (q : SignedPerm (Axis t s r A))

local notation "I" => Axis t s r A

variable [DecidableEq A] (a b : Axis t s r A) (positive : Bool)

theorem swap_axis : axisProduct (q * permute (Equiv.swap a b)) = axisProduct q := by
  apply prod_congr rfl
  intro i _
  have hs : sign (unitSign (q * permute (Equiv.swap a b)) (slot i)) =
      sign (unitSign q (slot i)) := by
    rw [sign,sign,unitSign_val,unitSign_val,mul_inv_rev,mul_sign,← map_inv,
      permute_sign,one_mul]
  exact hs

def extraAxis (i : I) : ℂ := if CompactAxis i then -1 else 1

theorem double_axis :
    axisProduct (q * simpleSwap a b true) * axisProduct q =
      extraAxis (q.π a) * extraAxis (q.π b) := by
  have h : axisProduct q * axisProduct q = 1 := by
    simp [axisProduct,← prod_mul_distrib,sign_sq]
  rw [simpleSwap,ite_eq_left rfl,plus,← mul_assoc,← mul_assoc,flip_axis,flip_axis,swap_axis]
  simp only [mul_perm,SignedPerm.flip,permute_perm,Perm.mul_apply,Perm.one_apply,
    Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [mul_assoc,mul_assoc,h,mul_one]
  rfl

theorem double_comparison (h : lastPair o a b true) :
    (-1 : ℂ) ^ changes o (q * simpleSwap a b true) q true =
      (if Long (RootTest.conjugation _ _ _ _) (-1) (q.π a) (q.π b)
        (rootCoefficient q a b true) then -1 else 1) *
      (extraAxis (q.π a) * extraAxis (q.π b)) := by
  rw [← root_comparison o q a b true false h (fun _ ↦ rfl), ← double_axis, changes_eq, changes_eq]
  simp only [orientation,Bool.false_eq_true,↓reduceIte]
  ring

end BMSZ.Counting.CartanB.Langlands.Chamber
