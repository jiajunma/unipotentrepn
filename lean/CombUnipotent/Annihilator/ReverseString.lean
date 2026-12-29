import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Basic.Complex.Basic

/-! # The opposite ordering of the root operators
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem reverse_string (H E F : End ℂ V) (hef : ∀ y : V, E (F y) = F (E y) + H y) (he : ∀ y : V, H (E y) = E (H y) + (2 : ℂ) • E y) (hf : ∀ y : V, H (F y) = F (H y) + (-2 : ℂ) • F y) :
  (∀ y : V, F (E y) = E (F y) + (-H) y) ∧ (∀ y : V, (-H) (F y) = F ((-H) y) + (2 : ℂ) • F y) ∧ (∀ y : V, (-H) (E y) = E ((-H) y) + (-2 : ℂ) • E y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    rw [hef, LinearMap.neg_apply, add_neg_cancel_right]
  · intro y
    rw [LinearMap.neg_apply, LinearMap.neg_apply, hf, map_neg, neg_smul, neg_add, neg_neg]
  · intro y
    rw [LinearMap.neg_apply, LinearMap.neg_apply, he, map_neg, neg_smul, neg_add]

end BMSZ.Counting.Continuation.AV.StringOperator
