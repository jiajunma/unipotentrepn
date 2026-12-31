import CombUnipotent.LeviExtension.WindowExactProjection
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Surjectivity follows by lifting along i and mapping the lift back by p -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {U V E F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (b : E →ₗ[ℂ] U) (p : U →ₗ[ℂ] E) (c : F →ₗ[ℂ] V) (r : V →ₗ[ℂ] F)
    (i : U →ₗ[ℂ] V)

/-- Surjectivity follows by lifting along i and mapping the lift back by p. -/
theorem window_exact_surjective (hc : ∀ x, r (c x) = x) (hi : ∀ x, i (b (p x)) = c (r (i x))) (h : Function.Surjective i) : Function.Surjective (r.comp (i.comp b)) := by
  intro y
  obtain ⟨x, hx⟩ := h (c y)
  refine ⟨p x, ?_⟩
  change r (i (b (p x))) = y
  calc
    r (i (b (p x))) = r (i x) :=
      window_exact_projection (b := b) (p := p) (c := c) (r := r) (i := i) hc hi x
    _ = r (c y) := by rw [hx]
    _ = y := hc y

end BMSZ.Theory.LeviExtension.CompactBase
