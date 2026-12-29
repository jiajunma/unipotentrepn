import CombUnipotent.AC.ReesReduction
import Mathlib.Algebra.DirectSum.Internal

/-! # Generation of the Rees subalgebra by a subspace in degree one -/

noncomputable section

namespace BMSZ.AC.Saturation.Rees
open Polynomial
open scoped Classical

variable {k R : Type} [Field k] [Ring R] [Algebra k R]
  (U : Submodule k R)

/-- The multiplicative family used for the word filtration. -/
abbrev words (n : ℕ) : Submodule k R := U ^ n

theorem increasing (h : 1 ≤ U) : Monotone (words U) :=
  fun _ _ hij ↦ pow_le_pow_right₀ h hij

def letter : U →ₗ[k] ring (words U) :=
  (termMap (words U) 1).comp (Submodule.inclusion (by rw [words,pow_one]))

theorem letter_val (x : U) : (letter U x).val = monomial 1 x.val := rfl

/-- The term at degree n of each word is in the algebra of the letters.
This uses distributivity in the submodule product. -/
theorem of_letters (A : Subalgebra k (ring (words U)))
    (h : ∀ x : U, letter U x ∈ A) (n : ℕ) (x : words U n) :
    term (words U) n x ∈ A := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := x
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp (show x ∈ (1 : Submodule k R) by
      simpa only [words,pow_zero] using hx)
    rw [term_scalar]
    exact A.algebraMap_mem _
  | succ n ih =>
    suffices ∀ a ∈ words U n * U, ∃ ha : a ∈ words U (n+1),
        term (words U) (n+1) ⟨a,ha⟩ ∈ A by
      exact (this x.val (by rw [words,← pow_succ]; exact x.prop)).choose_spec
    intro a ha
    refine Submodule.mul_induction_on (C := fun a ↦ ∃ ha : a ∈ words U (n+1),
      term (words U) (n+1) ⟨a,ha⟩ ∈ A) ha ?_ ?_
    · intro y hy z hz
      have hz' : z ∈ words U 1 := by rw [words,pow_one]; exact hz
      have hmul := A.mul_mem (ih ⟨y,hy⟩) (h ⟨z,hz⟩)
      change term (words U) n ⟨y,hy⟩ * term (words U) 1 ⟨z,hz'⟩ ∈ A at hmul
      rw [term_product] at hmul
      exact ⟨SetLike.mul_mem_graded (A := words U) hy hz',hmul⟩
    · rintro y z ⟨hy,hy'⟩ ⟨hz,hz'⟩
      refine ⟨(words U _).add_mem hy hz,?_⟩
      change termMap (words U) (n+1) (⟨y,hy⟩ + ⟨z,hz⟩) ∈ A
      rw [map_add]
      exact A.add_mem hy' hz'

theorem generated : Algebra.adjoin k (Set.range (letter U)) = ⊤ := by
  apply top_unique
  intro p _
  rw [← decomposition (words U) p]
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  exact of_letters U _ (fun x ↦ Algebra.subset_adjoin (Set.mem_range_self x))
    i ⟨p.val.coeff i,p.prop i⟩

end BMSZ.AC.Saturation.Rees
