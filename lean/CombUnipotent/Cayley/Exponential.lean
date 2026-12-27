import Mathlib.RingTheory.Nilpotent.Exp
import CombUnipotent.Orbit.NeutralTriple

/-! # Exponentiating the commutator by a nilpotent endomorphism -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

open IsNilpotent

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The commutator written as a sum of two commuting nilpotents. -/
def bracket (a : A) : Module.End ℚ A := Algebra.lmul ℚ A a + LinearMap.mulRight ℚ (-a)

theorem bracket_apply (a x : A) : bracket a x = a * x - x * a := by
  change a * x + x * (-a) = _
  rw [mul_neg,sub_eq_add_neg]

theorem right_pow (a x : A) (n : ℕ) :
    ((LinearMap.mulRight ℚ a : Module.End ℚ A)^n) x = x * a^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,mulRight_apply,mul_assoc,pow_succ a]

theorem right_nil {a : A} (h : IsNilpotent a) :
    IsNilpotent (LinearMap.mulRight ℚ a : Module.End ℚ A) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,LinearMap.ext fun x ↦ by rw [right_pow,hn,mul_zero]; rfl⟩

theorem right_exp {a : A} (h : IsNilpotent a) (x : A) :
    IsNilpotent.exp (LinearMap.mulRight ℚ a : Module.End ℚ A) x = x * IsNilpotent.exp a := by
  obtain ⟨n,hn⟩ := h
  have he : (LinearMap.mulRight ℚ a : Module.End ℚ A)^n = 0 :=
    LinearMap.ext fun y ↦ by rw [right_pow,hn,mul_zero]; rfl
  rw [exp_eq_sum he,exp_eq_sum hn,LinearMap.sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.smul_apply,right_pow,mul_smul_comm]

theorem left_right (a b : A) :
    Commute (Algebra.lmul ℚ A a) (LinearMap.mulRight ℚ b : Module.End ℚ A) :=
  LinearMap.ext fun x ↦ (mul_assoc a x b).symm

theorem nilpotent_bracket {a : A} (h : IsNilpotent a) : IsNilpotent (bracket a) :=
  (left_right _ _).isNilpotent_add (h.map (Algebra.lmul ℚ A)) (right_nil h.neg)

theorem conjugation {a : A} (h : IsNilpotent a) (x : A) :
    IsNilpotent.exp (bracket a) x = IsNilpotent.exp a * x * IsNilpotent.exp (-a) := by
  rw [bracket,exp_add_of_commute (left_right _ _) (h.map (Algebra.lmul ℚ A)) (right_nil h.neg),
    ← h.map_exp,mul_apply_eq_comp,right_exp h.neg,mul_assoc]
  rfl

end BMSZ.Cayley
