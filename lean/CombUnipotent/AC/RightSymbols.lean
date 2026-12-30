import CombUnipotent.AC.RightCoefficients

/-! # The image of a filtered right ideal in the commutative special fibre -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Polynomial Saturation.Rees
open scoped Classical

variable {k D : Type} [Field k] [Ring D] [Algebra k D]
  (F : ℕ → Submodule k D) [SetLike.GradedMonoid F] (h : Monotone F) (H : Submodule Dᵐᵒᵖ D)

/-- Multiply on the right upstairs. Only the reductions commute. -/
def symbolIdeal (comm : ∀ x y : Reduction F h, x*y = y*x) : Ideal (Reduction F h) where
  carrier := {z | ∃ p : ring F, (∀ i, p.val.coeff i ∈ H) ∧ quotient F h p = z}
  zero_mem' := ⟨0,fun i ↦ by rw [Subalgebra.coe_zero,coeff_zero]; exact H.zero_mem,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    refine ⟨p+q,fun i ↦ ?_,map_add _ _ _⟩
    rw [Subalgebra.coe_add,coeff_add]
    exact H.add_mem (hp i) (hq i)
  smul_mem' := by
    rintro a _ ⟨p,hp,rfl⟩
    obtain ⟨q,rfl⟩ := quotient_onto F h a
    exact ⟨p*q,right_product_coeff H hp q.val,(map_mul _ _ _).trans (comm _ _)⟩

/-- The zero level has no lower terms. -/
def previous : ℕ → Submodule k D
  | 0 => ⊥
  | i+1 => F i

include h in
theorem previous_le (i : ℕ) : previous F i ≤ F i := by
  cases i with
  | zero => exact bot_le
  | succ i => exact h (Nat.le_succ _)

theorem reduction_eq (p q : ring F) :
    quotient F h p = quotient F h q ↔
      ∀ i, p.val.coeff i - q.val.coeff i ∈ previous F i := by
  rw [equal_reduction_coeff]
  constructor
  · rintro ⟨e,hs⟩ (_|i)
    · rw [e,sub_self]
      exact Submodule.zero_mem _
    exact hs i
  intro he
  exact ⟨sub_eq_zero.mp (he 0),fun i ↦ he (i+1)⟩

end BMSZ.AC.IdealTransfer
