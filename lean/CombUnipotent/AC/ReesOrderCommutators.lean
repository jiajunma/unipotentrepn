import CombUnipotent.AC.ReesOrderGenerators
import CombUnipotent.AC.ReesShiftedCommutator

/-! # Commutativity of the order symbols from a Lie relation
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Polynomial
open scoped Classical

variable {k R L : Type} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup L] [Module k L]
variable (a b : R) (D : L →ₗ[k] R)
    (ha : ∀ r, Commute a r) (hb : ∀ r, Commute b r)
    (h : ∀ x y, ∃ z, D x * D y - D y * D x = a * D z)

theorem commute_constant (ha : ∀ r, Commute a r) (n : ℕ) (r : R) :
    Commute (C a) (monomial n r) := by
  show C a * monomial n r = monomial n r * C a
  rw [← monomial_zero_left,monomial_mul_monomial,monomial_mul_monomial,
    (ha r).eq,add_zero,zero_add]

include ha hb h in
theorem order_commutators (F : Set L) (hs : Submodule.span k F = ⊤) :
    ∀ x ∈ orderGenerators a b D F, ∀ y ∈ orderGenerators a b D F,
      ∃ w ∈ Algebra.adjoin k (orderGenerators a b D F), x * y - y * x = X * w := by
  let S := orderGenerators a b D F
  have hc : ∀ x ∈ ({X,C a,C b} : Set R[X]), ∀ y ∈ S, Commute x y := by
    intro x hx y hy
    obtain ⟨n,r,rfl⟩ := order_homogeneous a b D F y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact commute_X _
    · exact commute_constant a ha n r
    · exact commute_constant b hb n r
  intro x hx y hy
  rcases hx with hx | ⟨i,hiF,rfl⟩
  · exact ⟨0,Subalgebra.zero_mem _,by rw [(hc _ hx _ hy).eq,sub_self,mul_zero]⟩
  rcases hy with hy | ⟨j,_,rfl⟩
  · have hi : C (D i) * X ∈ S := Or.inr ⟨i,hiF,rfl⟩
    exact ⟨0,Subalgebra.zero_mem _,by rw [(hc _ hy _ hi).eq,sub_self,mul_zero]⟩
  obtain ⟨z,hz⟩ := h i j
  have hca : C a ∈ Algebra.adjoin k S :=
    Algebra.subset_adjoin (Or.inl (by simp))
  exact ⟨_,Subalgebra.mul_mem _ hca (all_letters a b D F hs z),
    shift_bracket _ _ _ _ hz⟩

end BMSZ.AC.Rees
