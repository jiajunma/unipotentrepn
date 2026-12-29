import CombUnipotent.AC.ReesPolynomial
import CombUnipotent.AC.ReesOrderPieces
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.GradedMonoid

/-! # The coefficient subalgebra for an increasing ring filtration -/

noncomputable section

namespace BMSZ.AC.Saturation.Rees
open Polynomial
open scoped Classical

variable {k R : Type} [Field k] [Ring R] [Algebra k R]
  (F : ℕ → Submodule k R) [SetLike.GradedMonoid F]

/-- A polynomial belongs if and only if every coefficient has the required order. -/
def ring : Subalgebra k (Polynomial R) where
  carrier := {p | ∀ i, p.coeff i ∈ F i}
  zero_mem' i := by rw [coeff_zero]; exact Submodule.zero_mem _
  add_mem' hp hq i := by rw [coeff_add]; exact Submodule.add_mem _ (hp i) (hq i)
  one_mem' i := by
    rw [coeff_one]
    split_ifs with hi
    · subst i; exact SetLike.one_mem_graded F
    exact Submodule.zero_mem _
  mul_mem' hp hq := coeff_product F (fun _ _ _ ha _ hb ↦ SetLike.mul_mem_graded ha hb) hp hq
  algebraMap_mem' c i := by
    rw [Polynomial.algebraMap_apply,coeff_C]
    split_ifs with hi
    · subst i
      simpa only [Algebra.smul_def,mul_one] using
        (F 0).smul_mem c (SetLike.one_mem_graded F)
    exact Submodule.zero_mem _

theorem mem_ring (p : Polynomial R) : p ∈ ring F ↔ ∀ i, p.coeff i ∈ F i := Iff.rfl

theorem mem_monomial (n : ℕ) (r : R) : monomial n r ∈ ring F ↔ r ∈ F n := by
  rw [mem_ring]
  refine ⟨fun h ↦ by simpa only [coeff_monomial_same] using h n,fun hr i ↦ ?_⟩
  rw [coeff_monomial_apply]
  split_ifs with hi
  · subst i; exact hr
  exact Submodule.zero_mem _

def term (n : ℕ) (x : F n) : ring F :=
  ⟨monomial n x.val,(mem_monomial F _ _).mpr x.prop⟩

variable (h : Monotone F)

theorem X_mem (h : Monotone F) : X ∈ ring F := by
  rw [← monomial_one_one_eq_X,mem_monomial]
  exact h (Nat.zero_le 1) (SetLike.one_mem_graded F)

/-- The coefficient filtration specializes the regular order variable of Issue 336. -/
def parameter (h : Monotone F) : Parameter (ring F) :=
  AC.Rees.orderVariable (ring F) (X_mem F h)

theorem parameter_val : (parameter F h).t.val = X := rfl

theorem in_parameter (p : ring F) :
    p ∈ (parameter F h).power 1 ↔
      p.val.coeff 0 = 0 ∧ ∀ i, p.val.coeff (i+1) ∈ F i := by
  rw [← parameter_image]
  constructor
  · rintro ⟨q,rfl⟩
    rw [pow_one]
    exact ⟨q.val,q.prop,rfl⟩
  rintro ⟨q,hq,he⟩
  exact ⟨⟨q,hq⟩,by rw [pow_one]; exact Subtype.ext he⟩

end BMSZ.AC.Saturation.Rees
