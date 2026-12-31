import CombUnipotent.LeviExtension.WindowExactInclusion
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The compressed inclusion is injective -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {U V E F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (b : E →ₗ[ℂ] U) (p : U →ₗ[ℂ] E) (c : F →ₗ[ℂ] V) (r : V →ₗ[ℂ] F)
    (i : U →ₗ[ℂ] V)

/-- The compressed inclusion is injective. -/
theorem window_exact_injective (b : E →ₗ[ℂ] U) (p : U →ₗ[ℂ] E) (c : F →ₗ[ℂ] V) (r : V →ₗ[ℂ] F) (i : U →ₗ[ℂ] V) (hb : ∀ x : E, p (b x) = x) (hi : ∀ x : U, i (b (p x)) = c (r (i x))) (h : Function.Injective i) : Function.Injective (r.comp (i.comp b)) := by
  intro x y hxy
  change r (i (b x)) = r (i (b y)) at hxy
  have hwin (z : E) : c (r (i (b z))) = i (b z) := by
    have hz := hi (b z)
    rw [hb z] at hz
    exact hz.symm
  have hcxy : c (r (i (b x))) = c (r (i (b y))) := congrArg c hxy
  rw [hwin x, hwin y] at hcxy
  have hbxy : b x = b y := h hcxy
  calc
    x = p (b x) := (hb x).symm
    _ = p (b y) := congrArg p hbxy
    _ = y := hb y

end BMSZ.Theory.LeviExtension.CompactBase
