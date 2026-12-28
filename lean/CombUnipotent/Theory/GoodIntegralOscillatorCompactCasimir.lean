import CombUnipotent.Theory.GoodIntegralOscillatorCompactBracket

/-! # The twisted unitary Casimir on polynomial highest vectors -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

variable {a : ℤ}

/-- Undo the common shift $a$ and the shift $n$ in the tube labels. -/
def act (a : ℤ) (r t : Point (Fin n)) (p : Poly (Slot (Fin n))) :=
  if r = t then field (row r t) p - ((a:ℂ) + n) • p else field (row r t) p

def part (x : Fin n → ℤ) (r t : Point (Fin n)) :=
  if r = t then (x r.1 - n) ^ 2 else
    if r.1 < t.1 then x r.1 - x t.1 else 0

def operator (n : ℕ) (a : ℤ) (p : Poly (Slot (Fin n))) :=
  ∑ r, ∑ t, act a r t (act a t r p)

def value (x : Fin n → ℤ) := ∑ r, ∑ t, part x r t

theorem diagonal (h : Model p (liftWeight x a)) (r : Point (Fin n)) :
    act a r r p = ((x r.1:ℂ) - n) • p := by
  rw [act,ite_eq_left rfl,h.degree,liftWeight,Int.cast_add,← sub_smul]
  congr 1
  ring

theorem piece (h : Model p (liftWeight x a)) (r t : Point (Fin n)) :
    act a r t (act a t r p) = (part x r t : ℂ) • p := by
  by_cases he : r = t
  · subst t
    rw [part,ite_eq_left rfl,diagonal h,act,ite_eq_left rfl,field_scale,h.degree,
      liftWeight,Int.cast_add,smul_smul,smul_smul,← sub_smul,Int.cast_pow,
      Int.cast_sub,Int.cast_natCast]
    congr 1
    ring
  rw [act,act,part,ite_eq_right he,ite_eq_right (Ne.symm he),ite_eq_right he]
  split
  · rename_i hlt
    have eq := bracket r t p
    rw [h.raise _ _ hlt.le he,field_zero,sub_zero,h.degree,h.degree,← sub_smul] at eq
    rw [eq,liftWeight,liftWeight,Int.cast_add,Int.cast_add,Int.cast_sub,add_sub_add_right_eq_sub]
  rename_i hn
  rw [h.raise _ _ (le_of_not_gt hn) (Ne.symm he),field_zero,Int.cast_zero,zero_smul]

theorem eigen (h : Model p (liftWeight x a)) :
    operator n a p = (value x : ℂ) • p := by
  simp only [operator,piece h,value,Int.cast_sum,Finset.sum_smul]

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
