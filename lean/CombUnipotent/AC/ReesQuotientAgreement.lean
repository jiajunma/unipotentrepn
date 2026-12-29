import CombUnipotent.AC.ReesKernel
import Mathlib.Analysis.Complex.Basic

/-! # A quotient equivalence with its formula on every representative
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem linear_quotient_agreement {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (p : X →ₗ[ℂ] U) (q : X →ₗ[ℂ] W)
    (hp : Function.Surjective p)
    (hq : Function.Surjective q)
    (h : ∀ x, p x = 0 ↔ q x = 0) :
  ∃ e : U ≃ₗ[ℂ] W, ∀ x, e (p x) = q x := by
  have k : LinearMap.ker p = LinearMap.ker q := by
    ext x
    exact h x
  refine ⟨(p.quotKerEquivOfSurjective hp).symm.trans
    ((Submodule.quotEquivOfEq _ _ k).trans (q.quotKerEquivOfSurjective hq)), ?_⟩
  intro x
  have hx : (p.quotKerEquivOfSurjective hp).symm (p x) =
      (LinearMap.ker p).mkQ x := by
    apply (p.quotKerEquivOfSurjective hp).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  simp only [LinearEquiv.trans_apply, hx]
  rfl

end BMSZ.AC.Rees
