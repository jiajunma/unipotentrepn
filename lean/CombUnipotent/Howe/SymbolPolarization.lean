import CombUnipotent.Howe.SymbolAdjoint

/-! # Recovering the value of a short test on an ordered word from powers -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module LieAlgebra
open scoped Classical

namespace LieData
variable {D : LieData} {d : ℕ} {t : Dual ℂ D.U}

theorem ShortTest.prefix_gen (h : D.ShortTest t (d+1)) (x : D.L) :
    D.ShortTest (D.prefixDual t (D.gen x)) d := by
  intro p hp
  exact h (x::p) (by rw [List.length_cons]; omega)

theorem ShortTest.swap (h : D.ShortTest t (d+1)) (x y : D.L) :
    (d:ℂ) * t (D.gen x * (D.gen y * D.gen x ^ (d-1))) =
      (d:ℂ) * t (D.gen y * D.gen x ^ d) := by
  cases d with
  | zero => simp
  | succ d =>
    have he := h (ad ℂ D.L x y :: List.replicate d x) (by simp)
    rw [word_cons,D.bracket_gen,word,List.map_replicate,List.prod_replicate,sub_mul,
      mul_assoc,mul_assoc,map_sub,sub_eq_zero] at he
    rw [Nat.add_sub_cancel,he,pow_succ']

theorem ShortTest.power_deriv (h : D.ShortTest t d) (x y : D.L) :
    HasDerivAt (fun a : ℂ ↦ t (D.gen (x + a • y)^d))
      ((d:ℂ) * t (D.gen y * D.gen x ^ (d-1))) 0 := by
  induction d generalizing t with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact hasDerivAt_const _ _
  | succ d ih =>
    let v := fun a : ℂ ↦ D.gen (x + a • y) ^ d
    let g := fun z : D.L ↦ D.prefixDual t (D.gen z)
    have u (z : D.L) : HasDerivAt (fun a : ℂ ↦ g z (v a))
        ((d:ℂ) * t (D.gen z * (D.gen y * D.gen x ^ (d-1)))) 0 := ih (h.prefix_gen z)
    have e (a : ℂ) : t (D.gen (x + a • y) ^ (d+1)) = g x (v a) + a * g y (v a) := by
      rw [pow_succ',map_add D.gen,map_smul D.gen,add_mul,smul_mul_assoc,map_add,map_smul,
        ← map_smul D.gen,← map_add D.gen]
      rfl
    simp_rw [e]
    convert (u x).add ((hasDerivAt_id' (0 : ℂ)).mul (u y)) using 1
    rw [zero_mul,add_zero,one_mul,h.swap,Nat.add_sub_cancel,Nat.cast_succ,add_mul,one_mul]
    simp only [v,zero_smul,add_zero]
    rfl

theorem ShortTest.polarize (h : D.ShortTest t d) (f : Dual ℂ D.L) (c : ℂ)
    (he : ∀ x, t (D.gen x ^ d) = c * f x ^ d) (l : List D.L) (hl : l.length = d) :
    t (word D.gen l) = c * word f l := by
  subst d
  induction l generalizing t c with
  | nil => simpa [word] using he 0
  | cons y l ih =>
    have hp (x : D.L) : D.prefixDual t (D.gen y) (D.gen x ^ l.length) =
        c * f y * f x ^ l.length := by
      rw [List.length_cons] at h he
      have h1 := h.power_deriv x y
      simp_rw [he] at h1
      have h2 := (((hasDerivAt_id' (0 : ℂ)).mul_const (f y)).const_add (f x)).pow
        (l.length+1) |>.const_mul c
      simp only [map_add,map_smul,smul_eq_mul] at h1
      have a := h1.unique h2
      simp only [zero_mul,add_zero,one_mul,Nat.add_sub_cancel] at a
      apply mul_left_cancel₀ (show ((l.length+1:ℕ):ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero l.length)
      change _ * t (D.gen y * D.gen x ^ l.length) = _
      rw [a]
      ring
    rw [word_cons,word_cons,← mul_assoc]
    exact ih (c * f y) (h.prefix_gen y) hp

end LieData
end BMSZ.Counting.Continuation.AV
