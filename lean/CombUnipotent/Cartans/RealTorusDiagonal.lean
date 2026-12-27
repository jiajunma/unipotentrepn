import CombUnipotent.Specht.CartanCoordinatesAction
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The real diagonal Cartan and its logarithmic coordinates -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines
variable {t s r : ℕ} {A : Type}

/-- Real points of the diagonal group in the hyperbolic basis. The two
weight lines of a torus axis have reciprocal eigenvalues. -/
def diagonal (t s r : ℕ) (A : Type) : Submonoid (LinesOf t s r A → ℂ) where
  carrier := {z | Torus z}
  one_mem' := ⟨by intro i; simp,by intro i; simp⟩
  mul_mem' {x y} hx hy := by
    refine ⟨fun i ↦ ?_,fun i ↦ ?_⟩
    · rw [Pi.mul_apply,Pi.mul_apply,mul_mul_mul_comm,hx.1 i,hy.1 i,one_mul]
    · rw [Pi.mul_apply,Pi.mul_apply,hx.2 i,hy.2 i,map_mul]

abbrev Diagonal (t s r : ℕ) (A : Type) := ↥(diagonal t s r A)

theorem isometry [DecidableEq A] [Fintype A] (z : Diagonal t s r A) :
    SpecialReal (Matrix.diagonal z.val) := (torus_iff _).mp z.property

def eval (z : Diagonal t s r A) (i : Axes t s r A) : ℂ := z.val (i,false)

theorem eval_ne (z : Diagonal t s r A) (i : Axes t s r A) : eval z i ≠ 0 :=
  left_ne_zero_of_mul_eq_one (z.property.1 (i,false))

theorem reciprocal (z : Diagonal t s r A) (i : Axes t s r A) :
    z.val (i,true) = (eval z i)⁻¹ := eq_inv_of_mul_eq_one_right (z.property.1 (i,false))

@[ext] theorem diagonal_ext {x y : Diagonal t s r A} (h : ∀ i, eval x i = eval y i) :
    x = y := by
  apply Subtype.ext
  funext ⟨i,b⟩
  cases b
  · exact h i
  · rw [reciprocal,reciprocal,h]

theorem eval_pair (z : Diagonal t s r A) (i : Fin t) :
    eval z (inl (i,true)) = (conj (eval z (inl (i,false))))⁻¹ := by
  have h := z.property.2 (inl (i,false),false)
  norm_num [bar,onLines_apply,realAction,complexPair,compact] at h
  rw [reciprocal] at h
  exact inv_eq_iff_eq_inv.mp h

theorem eval_compact (z : Diagonal t s r A) (i : Fin s ⊕ Fin r) :
    eval z (inr (inl i)) * conj (eval z (inr (inl i))) = 1 := by
  have h := z.property.2 (inr (inl i),false)
  norm_num [bar,onLines_apply,realAction,complexPair,compact] at h
  unfold eval
  rw [← h]
  exact z.property.1 (inr (inl i),false)

theorem eval_split (z : Diagonal t s r A) (i : A) :
    conj (eval z (inr (inr i))) = eval z (inr (inr i)) := by
  have h := z.property.2 (inr (inr i),false)
  simpa [eval,bar,onLines_apply,realAction,complexPair,compact] using h.symm

def signs (t s r : ℕ) : (A → ℤˣ) →* Diagonal t s r A where
  toFun x := ⟨splitSigns t s r x,splitSigns_torus _ _ _ x⟩
  map_one' := by
    apply diagonal_ext
    rintro (i|(k|a)) <;> simp [eval,splitSigns]
  map_mul' x y := by
    apply diagonal_ext
    rintro (i|(k|a)) <;> simp [eval,splitSigns]

/-- The real Lie algebra in the same coordinates, with the sum-root
convention on each complex pair. -/
def tangent (t s r : ℕ) (A : Type) : Submodule ℝ (Axes t s r A → ℂ) where
  carrier := {v |
    (∀ i, v (inl (i,true)) = -conj (v (inl (i,false)))) ∧
    (∀ i, v (inr (inl i)) = -conj (v (inr (inl i)))) ∧
    ∀ a, conj (v (inr (inr a))) = v (inr (inr a))}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    refine ⟨fun i ↦ ?_,fun i ↦ ?_,fun i ↦ ?_⟩
    · rw [Pi.add_apply,Pi.add_apply,hx.1 i,hy.1 i,map_add,neg_add]
    · rw [Pi.add_apply,map_add,neg_add,← hx.2.1 i,← hy.2.1 i]
    · rw [Pi.add_apply,map_add,hx.2.2 i,hy.2.2 i]
  smul_mem' a x hx := by
    have h (u : ℂ) : conj (a • u) = a • conj u := by simp [Algebra.smul_def]
    refine ⟨fun i ↦ ?_,fun i ↦ ?_,fun i ↦ ?_⟩
    · rw [Pi.smul_apply,Pi.smul_apply,hx.1 i,h,smul_neg]
    · rw [Pi.smul_apply,h,← smul_neg,← hx.2.1 i]
    · rw [Pi.smul_apply,h,hx.2.2 i]

abbrev Tangent (t s r : ℕ) (A : Type) := ↥(tangent t s r A)

end BMSZ.Counting.RealTorus
