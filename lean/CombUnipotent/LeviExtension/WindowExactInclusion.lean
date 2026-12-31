import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Specialize intertwining at b x and use hb -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {U V E F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (b : E →ₗ[ℂ] U) (p : U →ₗ[ℂ] E) (c : F →ₗ[ℂ] V) (r : V →ₗ[ℂ] F)
    (i : U →ₗ[ℂ] V)

/-- Specialize intertwining at b x and use hb. -/
theorem window_exact_inclusion (hb : ∀ x : E, p (b x) = x)
    (hi : ∀ x : U, i (b (p x)) = c (r (i x))) :
    ∀ x : E, c (r (i (b x))) = i (b x) := by
  intro x
  rw [← hi (b x), hb x]

end BMSZ.Theory.LeviExtension.CompactBase
