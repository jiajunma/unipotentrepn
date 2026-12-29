import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Prod

/-! # The polynomial action on the second summand -/

namespace BMSZ.AC.Graph
open MvPolynomial
open scoped Classical IsMulCommutative

theorem vertical_eval {k ι M W : Type} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup W] [Module k W] [Module (MvPolynomial ι k) W] [IsScalarTower k (MvPolynomial ι k) W]
    (T : MvPolynomial ι k →ₐ[k] Module.End k (M × W))
    (hX : ∀ i (q : W), T (X i) (0,q) = (0,(X i : MvPolynomial ι k) • q))
    (p : MvPolynomial ι k) (q : W) :
  T p (0,q) = (0,p • q) :=
  by
    induction p using MvPolynomial.induction_on generalizing q with
    | C a =>
      change T (algebraMap k (MvPolynomial ι k) a) (0,q) = (0,(algebraMap k (MvPolynomial ι k) a) • q)
      rw [T.commutes, IsScalarTower.algebraMap_smul]
      change (a : k) • ((0 : M), q) = (0,a • q)
      exact Prod.ext (smul_zero a) rfl
    | add p r hp hr =>
      rw [map_add, LinearMap.add_apply, hp q, hr q, add_smul]
      exact Prod.ext (zero_add (0 : M)) rfl
    | mul_X p i hp =>
      rw [map_mul, Module.End.mul_apply, hX i q, hp, mul_smul]

end BMSZ.AC.Graph
