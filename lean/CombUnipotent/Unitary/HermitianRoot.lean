import CombUnipotent.Unitary.UnipotentRatio
import CombUnipotent.Orbit.OperatorRoot

/-! # Self-adjoint polynomial roots and the isometric correction -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace Isometry
open Hermitian
open Jordan HalfFlag
variable {n m : ℕ} {f : V ≃ₗ[ℂ] W} {L : Module.End ℂ V}

open Polynomial

theorem eval_real (h : Adjoint Q L) (q : ℝ[X]) (x y : V) :
    Q.B (aeval L (q.map (algebraMap ℝ ℂ)) x) y =
    Q.B x (aeval L (q.map (algebraMap ℝ ℂ)) y) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,Q.add,
      Q.add_right,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_C,map_mul,aeval_C,aeval_X_pow,Module.End.mul_eq_comp,
      comp_apply,comp_apply,Module.algebraMap_end_apply,Module.algebraMap_end_apply,
      Q.smul,Q.smul_right,h.pow_adj]
    simp

theorem root (h : Adjoint Q L) (hu : IsNilpotent (L-1))
    (hc : ∀ x, T (L x) = L (T x)) :
    ∃ A : Module.End ℂ V, A*A = L ∧ Adjoint Q A ∧ ∀ x, T (A x) = A (T x) := by
  obtain ⟨r,hr⟩ := hu
  obtain ⟨q,hq⟩ := SquareRoot.unipotent (K := ℝ) r
  refine ⟨aeval L (q.map (algebraMap ℝ ℂ)),?_,⟨h.nonsingular,eval_real h q⟩,
    SquareRoot.eval_commute hc _⟩
  rw [aeval_map_algebraMap]
  exact SquareRoot.eval_root (by rw [map_pow,map_sub,aeval_X,map_one,hr]) hq

theorem adjust [FiniteDimensional ℂ V] (X : Adjoint Q T) (Y : Adjoint R N)
    (p : Primitive Q R T N f) (ht : T^m = 0) :
    ∃ g, Preserves Q R g ∧ ∀ x, N (g x) = g (T x) := by
  obtain ⟨L,h⟩ := compares X R f
  obtain ⟨A,ha,he,hc⟩ := root (h.adjoint X) (unipotent X Y p h ht)
    (h.commute X Y p.commute)
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofInjectiveEndo A (by
    intro x y hxy
    apply h.injective Y
    rw [← ha,Module.End.mul_eq_comp,comp_apply,comp_apply,hxy])
  have hi (x y : V) : Q.B (e x) (e y) = R.B (f x) (f y) := by
    change Q.B (A x) (A y) = _
    rw [← he.adj]
    change Q.B ((A*A) x) y = _
    rw [ha,h]
  refine ⟨e.symm.trans f,?_,?_⟩
  · intro x y
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,← hi,
      e.apply_symm_apply,e.apply_symm_apply]
  · intro x
    rw [LinearEquiv.trans_apply,p.commute,LinearEquiv.trans_apply]
    apply congrArg f
    apply e.injective
    rw [← show T (e (e.symm x)) = e (T (e.symm x)) from hc _,
      e.apply_symm_apply,e.apply_symm_apply]

end Isometry

end BMSZ.TypeA.Induction
