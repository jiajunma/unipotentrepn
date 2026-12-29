import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Polynomial evaluation on commuting operators
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem evaluate_commuting {k I R : Type} [Field k] [Ring R] [Algebra k R]
    (d : I → R)
    (h : ∀ i j, Commute (d i) (d j)) :
  ∃ F : MvPolynomial I k →ₐ[k] R, ∀ i, F (MvPolynomial.X i) = d i := by
  let B := Algebra.adjoin k (Set.range d)
  have hB : IsMulCommutative B := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact h a b
  letI : CommSemiring B :=
    { (inferInstance : Semiring B) with
      mul_comm := fun a b ↦ Subtype.ext (setLike_mul_comm a.prop b.prop) }
  let f : I → B := fun i ↦ ⟨d i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  refine ⟨B.val.comp (MvPolynomial.aeval f), ?_⟩
  intro i
  simp [f]

end BMSZ.AC.Rees
