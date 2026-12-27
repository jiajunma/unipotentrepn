import CombUnipotent.Cayley.RatioForm

/-! # Isometric adjustment with preservation of all skew intertwining relations -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Polar
open Polynomial

variable {C : ClassicalSpace V} [FiniteDimensional ℂ V]

open Moment

variable (C) (f : V ≃ₗ[ℂ] V)

/-- A polar factor compatible with both real structures. Every skew
operator intertwined by the original equivalence is still intertwined. -/
theorem adjust (hj : ∀ x, C.J (f x) = f (C.J x)) (hl : ∀ x, C.L (f x) = f (C.L x)) :
    ∃ g : V ≃ₗ[ℂ] V, CartanIso C C g ∧
      ∀ T ∈ C.g, ∀ U ∈ C.g, (∀ x, U (f x) = f (T x)) → ∀ x, U (g x) = g (T x) := by
  obtain ⟨q,hq,hj'⟩ := existence C f hj hl
  let A := aeval (ratio C f) q
  have hA : A * A = ratio C f := hq
  have hi : Function.Injective A := by
    intro x y h
    apply (Space.graded C).ratio_injective (Space.graded C) f
    change ratio C f x = ratio C f y
    rw [← hA]
    exact congrArg A h
  let P := LinearEquiv.ofInjectiveEndo A hi
  have hb (x y : V) : C.B (P x) (P y) = C.B (f x) (f y) := by
    have ha (x y : V) : C.B (ratio C f x) y = C.B x (ratio C f y) :=
      (Space.graded C).ratio_adjoint (Space.graded C) f x y
    change C.B (A x) (A y) = _
    rw [← SquareRoot.eval_adjoint ha q (A x) y]
    change C.B ((A * A) x) y = _
    rw [hA,form]
  have hk (T U : Module.End ℂ V) (ht : ∀ x, T (ratio C f x) = ratio C f (T x))
      (hu : ∀ x, U (f x) = f (T x)) (x : V) :
      U ((P.symm.trans f) x) = (P.symm.trans f) (T x) := by
    have he (v : V) : T (P v) = P (T v) := SquareRoot.eval_commute ht q v
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,hu]
    apply congrArg f
    apply P.injective
    rw [← he,P.apply_symm_apply,P.apply_symm_apply]
  refine ⟨P.symm.trans f,⟨⟨rfl,rfl,?_,?_⟩,hk _ _ (l C f hl) hl⟩,?_⟩
  · intro x y
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,← hb,P.apply_symm_apply,P.apply_symm_apply]
  · intro x
    have he (v : V) : C.J (P v) = P (C.J v) := hj' v
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,hj]
    apply congrArg f
    apply P.injective
    rw [← he,P.apply_symm_apply,P.apply_symm_apply]
  · intro T ht U hu h
    exact hk T U (Signed.ratio_commutes C ht hu f h) h

end Polar

end BMSZ.Cayley
