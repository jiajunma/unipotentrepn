import CombUnipotent.LeviExtension.LineEvaluation
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Weak derivatives in a subspace -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module

/-- An algebraic subspace contains every weak derivative of a curve with values in it. -/
theorem weak_derivative_mem {X : Type} [AddCommGroup X] [Module ℂ X]
    (L : Submodule ℂ X) (A : ℂ → X) (b : X) (hA : ∀ z, A z ∈ L)
    (hd : ∀ f : Dual ℂ X, HasDerivAt (fun z ↦ f (A z)) (f b) 0) :
  b ∈ L := by
  classical
  apply (Submodule.Quotient.mk_eq_zero L).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  have h := hd (f.comp L.mkQ)
  have hfun : (fun z ↦ (f.comp L.mkQ) (A z)) = (fun _ ↦ 0) := by
    funext z
    rw [LinearMap.comp_apply, show L.mkQ (A z) = 0 from (Submodule.Quotient.mk_eq_zero L).mpr (hA z), map_zero]
  rw [hfun] at h
  simpa [LinearMap.comp_apply] using h.unique (hasDerivAt_const _ _)

end BMSZ.Theory.LeviExtension.CompactLift
