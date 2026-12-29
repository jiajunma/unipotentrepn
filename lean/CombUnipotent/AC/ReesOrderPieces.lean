import CombUnipotent.AC.ReesProjectProduct
import CombUnipotent.AC.ReesProjectLetter
import CombUnipotent.AC.ReesProjectTwice
import CombUnipotent.AC.PositiveGrading

/-! # The coefficient grading of a polynomial subalgebra
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Polynomial
open scoped Classical

variable {k R : Type} [Field k] [Ring R] [Algebra k R]

theorem mono_adjoin (S : Set R[X]) (hs : ∀ z ∈ S, ∃ n a, z = monomial n a)
    (p : R[X]) (hp : p ∈ Algebra.adjoin k S) :
    ∀ n, monomial n (p.coeff n) ∈ Algebra.adjoin k S := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨n,a,rfl⟩ := hs x hx
    exact mono_of_letter _ _ _ (Algebra.subset_adjoin hx)
  | algebraMap c =>
    exact mono_of_letter _ 0 (algebraMap k R c) ((Algebra.adjoin k S).algebraMap_mem c)
  | add p q _ _ hp hq =>
    intro n
    rw [coeff_add,map_add]
    exact Subalgebra.add_mem _ (hp n) (hq n)
  | mul p q _ _ hp hq => exact mono_multiply _ p q hp hq

open Saturation

variable (B : Subalgebra k R[X]) (hX : X ∈ B)

/-- The order variable is regular over every coefficient ring. -/
def orderVariable : Parameter B where
  t := ⟨X,hX⟩
  central x := Subtype.ext (commute_X x.val).eq
  regular := by
    intro x y h
    exact Subtype.ext (isRegular_X.1 (congrArg Subtype.val h))

variable (hp : ∀ p ∈ B, ∀ n, monomial n (p.coeff n) ∈ B)

def orderProjection (n : ℕ) : B →+ B where
  toFun p := ⟨_,hp p.val p.prop n⟩
  map_zero' := by
    apply Subtype.ext
    change monomial n ((0 : R[X]).coeff n) = 0
    rw [coeff_zero,map_zero]
  map_add' p q := by
    apply Subtype.ext
    change monomial n ((p.val + q.val).coeff n) =
      monomial n (p.val.coeff n) + monomial n (q.val.coeff n)
    rw [coeff_add,map_add]

def orderPieces : Pieces (orderVariable B hX) where
  part := orderProjection B hp
  split x := by
    refine ⟨x.val.natDegree + 1,Subtype.ext ?_⟩
    change B.val (∑ i ∈ Finset.range (x.val.natDegree + 1), orderProjection B hp i x) = x.val
    rw [map_sum]
    exact x.val.as_sum_range.symm
  same i x := Subtype.ext ((project_diagonal x.val i i).trans (if_pos rfl))
  other h x := Subtype.ext ((project_diagonal x.val _ _).trans (if_neg h))
  product i j x y := by
    apply Subtype.ext
    change monomial (i+j) ((monomial i (x.val.coeff i) * monomial j (y.val.coeff j)).coeff (i+j)) =
      monomial i (x.val.coeff i) * monomial j (y.val.coeff j)
    rw [monomial_mul_monomial,coeff_monomial_same]
  parameter := by
    apply Subtype.ext
    exact congrArg (monomial 1) (coeff_monomial_same 1 (1 : R))

end BMSZ.AC.Rees
