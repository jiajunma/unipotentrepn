import CombUnipotent.Cartans.RealParameterSort

/-! # Orientation product of the imaginary roots joining compact axes -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands.Chamber
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Roots OAI.Saxl
variable {m n : ℕ}

variable {t s r : ℕ} {A : Type} (o : Axis t s r A ≃ Fin n) (q : SignedPerm (Axis t s r A))

abbrev slot (i : Fin (s+r)) : Axis t s r A := plane (finSumFinEquiv.symm i)

def sourceRank (i : Fin (s+r)) := o (q.π.symm (slot i))

theorem source_inj : Function.Injective (sourceRank o q) := by
  intro i j h
  exact finSumFinEquiv.symm.injective (Sum.inl.inj (Sum.inr.inj (q.π.symm.injective
    (o.injective h))))

def ranked : Perm (Fin (s+r)) := orderPerm (source_inj o q)

def sign (x : ℤˣ) : ℂ := x.val

theorem sign_sq (x : ℤˣ) : sign x * sign x = 1 := by
  rcases Int.units_eq_one_or x with h|h <;> norm_num [sign,h]

theorem sign_mul (x y : ℤˣ) : sign (x*y) = sign x * sign y := by simp [sign]

theorem sign_image {I : Type} (g : SignedPerm I) (i : I) :
    sign (unitSign g (g.π i)) = g.ε i := by
  rw [sign,unitSign_val,inv_sign]
  simp

def comparePair (i j : Fin (s+r)) :=
  sign (direction o q true (slot i) (slot j)) * sign (direction o q false (slot i) (slot j))

theorem comparePair_eq (i j : Fin (s+r)) :
    comparePair o q i j = if ranked o q i < ranked o q j then 1 else -1 := by
  have he : ranked o q i < ranked o q j ↔ before o q (slot i) (slot j) :=
    order_iff (source_inj o q) i j
  by_cases h : before o q (slot i) (slot j)
  · simp [comparePair,direction,he,h,sign_sq]
  · have hh (x : ℤˣ) : sign x * sign (-x) = -1 := by
      rw [show sign (-x) = -sign x by simp [sign], mul_neg, sign_sq]
    simp [comparePair,direction,he,h,hh]

def longProduct := ∏ j, ∏ i ∈ Iio j, comparePair o q i j

theorem long_eq : longProduct o q = ordinary true (ranked o q) := by
  change longProduct o q = signC _
  rw [signC_def,Perm.sign_eq_prod_prod_Iio]
  simp [longProduct,comparePair_eq,apply_ite]

variable (g : N t s r A)

def compactMove := block finSumFinEquiv (g.1.2,g.2)

theorem slot_move (i : Fin (s+r)) :
    slot (t := t) (A := A) ((compactMove g).π i) = (realIncl g).π (slot i) := by
  rw [slot,slot,plane_image]
  change plane (finSumFinEquiv.symm (finSumFinEquiv (planes g (finSumFinEquiv.symm i)))) = _
  rw [symm_apply_apply]

theorem ranked_move : ranked o (realIncl g * q) * (compactMove g).π = ranked o q := by
  apply reorder
  intro i
  rw [sourceRank,sourceRank,slot_move]
  change o (q.π.symm ((realIncl g).π.symm ((realIncl g).π (slot i)))) = _
  rw [symm_apply_apply]

theorem long_move :
    longProduct o (realIncl g*q) = compactSign (compactMove g) * longProduct o q := by
  rw [long_eq,long_eq, ← ranked_move o q g, compact_sign, map_mul]
  change _ = ordinary true (compactMove g).π * _
  rw [mul_left_comm, ordinary_sq, mul_one]

end BMSZ.Counting.CartanB.Langlands.Chamber
