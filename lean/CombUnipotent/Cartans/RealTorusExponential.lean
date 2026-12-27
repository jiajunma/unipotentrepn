import CombUnipotent.Cartans.RealTorusDiagonal

/-! # The exponential map and the signs of the real split coordinates -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines Complex
variable {t s r : ℕ} {A : Type}

def signed (v : Tangent t s r A) : LinesOf t s r A → ℂ :=
  fun x ↦ if x.2 then -v.val x.1 else v.val x.1

theorem signed_real (v : Tangent t s r A) (x : LinesOf t s r A) :
    signed v (bar t s r A x) = conj (signed v x) := by
  rcases x with ⟨⟨i,_|_⟩|(k|a),b⟩ <;> cases b <;>
    norm_num [bar,onLines_apply,realAction,complexPair,compact,signed,v.property.1,v.property.2.2]
  · exact congrArg Neg.neg (v.property.2.1 k) |>.trans (neg_neg _)
  · exact v.property.2.1 k

def exponential (v : Tangent t s r A) : Diagonal t s r A :=
  ⟨fun x ↦ exp (signed v x),by
    refine ⟨?_,fun x ↦ by simp only [signed_real,exp_conj]⟩
    rintro ⟨i,b⟩
    rw [← exp_add]
    cases b <;> simp [signed]⟩

theorem eval_exp (v : Tangent t s r A) (i : Axes t s r A) :
    eval (exponential v) i = exp (v.val i) := rfl

theorem eval_one (i : Axes t s r A) : eval 1 i = 1 := rfl
theorem eval_mul (x y : Diagonal t s r A) (i : Axes t s r A) :
    eval (x*y) i = eval x i * eval y i := rfl

theorem exp_zero : exponential (0 : Tangent t s r A) = 1 := by
  apply diagonal_ext
  intro i
  exact Complex.exp_zero

theorem exp_add (v w : Tangent t s r A) :
    exponential (v+w) = exponential v * exponential w := by
  apply diagonal_ext
  intro i
  exact Complex.exp_add (v.val i) (w.val i)

theorem split_exp (v : Tangent t s r A) (a : A) :
    0 < (eval (exponential v) (inr (inr a))).re := by
  obtain ⟨x,hx⟩ := conj_eq_iff_real.mp (v.property.2.2 a)
  rw [eval_exp,hx,← ofReal_exp,ofReal_re]
  exact Real.exp_pos x

def component (z : Diagonal t s r A) (a : A) : ℤˣ :=
  if (eval z (inr (inr a))).re < 0 then -1 else 1

theorem component_form (x : A → ℤˣ) (v : Tangent t s r A) :
    component (signs t s r x * exponential v) = x := by
  funext a
  have hp := split_exp v a
  unfold component
  rw [eval_mul]
  change (if (((x a).val : ℂ) * _).re < 0 then _ else _) = _
  rcases Int.units_eq_one_or (x a) with h|h <;> simp [h,hp,hp.not_gt]

theorem unique_component {x y : A → ℤˣ} {u v : Tangent t s r A}
    (h : signs t s r x * exponential u = signs t s r y * exponential v) : x = y := by
  exact (component_form x u).symm.trans ((congrArg component h).trans (component_form y v))

end BMSZ.Counting.RealTorus
