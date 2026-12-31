import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Applying r reduces the claim by hc -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {U V E F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (b : E →ₗ[ℂ] U) (p : U →ₗ[ℂ] E) (c : F →ₗ[ℂ] V) (r : V →ₗ[ℂ] F)
    (i : U →ₗ[ℂ] V)

/-- Applying r reduces the claim by hc. -/
theorem window_exact_projection (hc : ∀ x : F, r (c x) = x) (hi : ∀ x : U, i (b (p x)) = c (r (i x))) : ∀ x : U, r (i (b (p x))) = r (i x) := by
  intro x
  exact (congrArg r (hi x)).trans (hc (r (i x)))

end BMSZ.Theory.LeviExtension.CompactBase
