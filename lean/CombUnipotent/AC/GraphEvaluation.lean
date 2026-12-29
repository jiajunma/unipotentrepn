import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Prod

/-! # Commuting substitutions and the extension identity -/

namespace BMSZ.AC.Graph
open MvPolynomial
open scoped Classical IsMulCommutative

theorem commuting_eval {k ι V : Type} [Field k] [AddCommGroup V] [Module k V] (A : ι → Module.End k V)
    (hc : ∀ i j, Commute (A i) (A j)) :
  ∃ T : MvPolynomial ι k →ₐ[k] Module.End k V, ∀ i, T (X i) = A i :=
  by
    have hp : (Set.range A).Pairwise Commute := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      exact hc i j
    letI : IsMulCommutative (Algebra.adjoin k (Set.range A)) :=
      Algebra.isMulCommutative_adjoin k hp
    let v : ι → Algebra.adjoin k (Set.range A) := fun i =>
      ⟨A i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
    refine ⟨(Algebra.adjoin k (Set.range A)).val.comp (MvPolynomial.aeval v), ?_⟩
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl

theorem extension_difference {k ι M W : Type} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup W] [Module k W] [Module (MvPolynomial ι k) W] [IsScalarTower k (MvPolynomial ι k) W]
    (T : MvPolynomial ι k →ₐ[k] Module.End k (M × W))
    (h : ∀ p (q : W), T p (0,q) = (0,p • q))
    (i : ι) (m n : M) (v : W) (hi : T (X i) (m,0) = (n,v))
    (p : MvPolynomial ι k) :
  (T p (n,0)).2 - (T ((X i) * p) (m,0)).2 = -(p • v) :=
  by
    rw [mul_comm (X i) p, map_mul, Module.End.mul_apply, hi]
    have e : (n, v) = (n, (0 : W)) + ((0 : M), v) := by simp
    rw [e, map_add, h, Prod.snd_add, sub_add_eq_sub_sub, sub_self, zero_sub]

end BMSZ.AC.Graph
