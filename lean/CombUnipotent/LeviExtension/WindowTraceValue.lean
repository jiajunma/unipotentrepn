import CombUnipotent.LeviExtension.WindowTraceUnit
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Compute the compressed window trace from the retraction and scalar-action hypotheses -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {A V E : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (b : E →ₗ[ℂ] V) (p : V →ₗ[ℂ] E) (a : A)

/-- Compute the compressed window trace from the retraction and scalar-action hypotheses. -/
theorem window_trace_value (hp : ∀ x : E, p (b x) = x)
    (ha : ∀ k : Fin (Module.finrank ℂ E), a • b ((Module.finBasis ℂ E) k) = b ((Module.finBasis ℂ E) k)) :
    LinearMap.trace ℂ E (p.comp ((Algebra.lsmul ℂ ℂ V a).comp b)) =
      (Module.finrank ℂ E : ℂ) := by
  rw [window_trace_unit (b := b) (p := p) (a := a) hp ha]
  exact LinearMap.trace_id ℂ E

end BMSZ.Theory.LeviExtension.CompactBase
