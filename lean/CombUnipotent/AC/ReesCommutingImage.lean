import Mathlib.RingTheory.FiniteType

/-! # Surjective image of an algebra whose generators commute after projection
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k R : Type} [Field k] [Ring R] [Algebra k R]
variable {B : Type} [Ring B] [Algebra k B]

theorem commute_projection (p : B →ₐ[k] R) (hs : Function.Surjective p)
    (S : Set B) (hS : Algebra.adjoin k S = ⊤)
    (hc : ∀ x ∈ S, ∀ y ∈ S, Commute (p x) (p y)) :
    ∀ a b : R, a * b = b * a := by
  have hm (r : R) : r ∈ Algebra.adjoin k (p '' S) := by
    obtain ⟨z,rfl⟩ := hs r
    rw [Algebra.adjoin_image,hS]
    exact ⟨z,by trivial,rfl⟩
  intro a b
  apply Commute.eq
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hm b) ?_
  rintro _ ⟨x,hx,rfl⟩
  apply Commute.symm
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hm a) ?_
  rintro _ ⟨y,hy,rfl⟩
  exact hc x hx y hy

end BMSZ.AC.Rees
