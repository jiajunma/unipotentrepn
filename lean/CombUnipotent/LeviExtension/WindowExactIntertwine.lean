import CombUnipotent.LeviExtension.WindowExactInclusion
import CombUnipotent.LeviExtension.WindowExactProjection
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The compressed maps intertwine under the window identities -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {U V E F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (b : E →ₗ[ℂ] U) (p : U →ₗ[ℂ] E) (c : F →ₗ[ℂ] V) (r : V →ₗ[ℂ] F)
    (i : U →ₗ[ℂ] V)

/-- The compressed maps intertwine under the window identities. -/
theorem window_exact_intertwine
    (hb : ∀ x : E, p (b x) = x)
    (hc : ∀ x : F, r (c x) = x)
    (hi : ∀ x : U, i (b (p x)) = c (r (i x)))
    (f : Module.End ℂ U) (g : Module.End ℂ V)
    (h : ∀ x : U, g (i x) = i (f x)) :
    (r.comp (g.comp c)).comp (r.comp (i.comp b)) =
      (r.comp (i.comp b)).comp (p.comp (f.comp b)) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  have Hincl : c (r (i (b x))) = i (b x) := by
    have h1 := hi (b x)
    rw [hb x] at h1
    exact h1.symm
  have Hproj : r (i (b (p (f (b x))))) = r (i (f (b x))) := by
    have h1 := congrArg (fun z => r z) (hi (f (b x)))
    rw [hc (r (i (f (b x))))] at h1
    exact h1
  rw [Hincl, h (b x), Hproj]

end BMSZ.Theory.LeviExtension.CompactBase
