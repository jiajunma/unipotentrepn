import CombUnipotent.Cartans.RealTorusExponential

/-! # The full logarithmic kernel in the real matrix torus -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines Complex
variable {t s r : ℕ} {A : Type}

abbrev Circles (t s r : ℕ) := Fin t ⊕ Fin s ⊕ Fin r

def turn (n : ℤ) := (n : ℂ) * (2 * π * I)

theorem conj_turn (n : ℤ) : conj (turn n) = -turn n := by simp [turn,map_ofNat]

def turns (n : Circles t s r → ℤ) : Axes t s r A → ℂ
  | .inl (i,_) => turn (n (inl i))
  | .inr (.inl k) => turn (n (inr k))
  | .inr (.inr _) => 0

def loop (n : Circles t s r → ℤ) : Tangent t s r A :=
  ⟨turns n,by
    refine ⟨fun _ ↦ ?_,fun _ ↦ ?_,fun _ ↦ ?_⟩ <;> simp [turns,conj_turn]⟩

theorem exp_loop (n : Circles t s r → ℤ) :
    exponential (loop (A := A) n) = 1 := by
  apply diagonal_ext
  intro i
  rw [eval_exp,eval_one]
  rcases i with ⟨i,b⟩|(k|a)
  · exact exp_eq_one_iff.mpr ⟨n (inl i),rfl⟩
  · exact exp_eq_one_iff.mpr ⟨n (inr k),rfl⟩
  · exact Complex.exp_zero

/-- No winding on a real split axis. Both members of a complex
pair have the same winding in the sum convention. -/
theorem kernel (v : Tangent t s r A) :
    exponential v = 1 ↔ ∃ n, v = loop n := by
  constructor
  · intro h
    have hh (i : Axes t s r A) : ∃ m, v.val i = turn m := by
      apply exp_eq_one_iff.mp
      rw [← eval_exp,h,eval_one]
    choose m hm using hh
    refine ⟨Sum.elim (fun i ↦ m (inl (i,false))) (fun k ↦ m (inr (inl k))),?_⟩
    apply Subtype.ext
    funext i
    rcases i with ⟨i,_|_⟩|(k|a)
    · exact hm _
    · rw [v.property.1,hm,conj_turn,neg_neg]
      rfl
    · exact hm _
    · have hx := v.property.2.2 a
      rw [hm,conj_turn,← hm] at hx
      change v.val (inr (inr a)) = 0
      linear_combination (-1/2 : ℂ) * hx
  · rintro ⟨n,rfl⟩
    exact exp_loop n

theorem same_log (v w : Tangent t s r A) :
    exponential v = exponential w ↔ exponential (v-w) = 1 := by
  constructor
  · intro h
    apply diagonal_ext
    intro i
    rw [eval_exp,eval_one]
    change exp (v.val i - w.val i) = 1
    rw [exp_sub,← eval_exp,← eval_exp,h,div_self (eval_ne _ _)]
  · intro h
    have he := RealTorus.exp_add (v-w) w
    rwa [h,one_mul,sub_add_cancel] at he

end BMSZ.Counting.RealTorus
