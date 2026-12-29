import CombUnipotent.AC.ReesOrderPieces
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Finitely many linear letters and two coefficients of order zero
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Polynomial
open scoped Classical

variable {k R L : Type} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup L] [Module k L]
variable (a b : R) (D : L →ₗ[k] R) (F : Set L)

/-- The extra variable measures only the number of Lie letters.
The two original parameters remain in the coefficient ring. -/
def orderGenerators : Set R[X] :=
  {X, C a, C b} ∪ (fun x ↦ C (D x) * X) '' F

theorem order_finite (hf : F.Finite) : (orderGenerators a b D F).Finite :=
  (((Set.finite_singleton (C b)).insert (C a)).insert X).union (hf.image _)

theorem order_homogeneous :
    ∀ p ∈ orderGenerators a b D F, ∃ n r, p = monomial n r := by
  rintro p (hp | ⟨x,_,rfl⟩)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1,1,rfl⟩
    · exact ⟨0,a,rfl⟩
    · exact ⟨0,b,rfl⟩
  exact ⟨1,D x,C_mul_X_eq_monomial⟩

theorem all_letters (hs : Submodule.span k F = ⊤) (x : L) :
    C (D x) * X ∈ Algebra.adjoin k (orderGenerators a b D F) := by
  have hx : x ∈ Submodule.span k F := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact Algebra.subset_adjoin (Or.inr ⟨y,hy,rfl⟩)
  | zero => simp
  | add r s _ _ hr hs =>
    rw [map_add,map_add,add_mul]
    exact Subalgebra.add_mem _ hr hs
  | smul c y _ hy =>
    rw [map_smul,Algebra.smul_def, map_mul, mul_assoc]
    exact (Algebra.adjoin k (orderGenerators a b D F)).mul_mem
      ((Algebra.adjoin k (orderGenerators a b D F)).algebraMap_mem c) hy

end BMSZ.AC.Rees
