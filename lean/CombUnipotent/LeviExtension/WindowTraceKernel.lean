import CombUnipotent.LeviExtension.WindowTraceZero
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The compressed trace vanishes under the window annihilation hypothesis -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {A V E : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (b : E →ₗ[ℂ] V) (p : V →ₗ[ℂ] E) (a : A)

/-- The compressed trace vanishes under the window annihilation hypothesis. -/
theorem window_trace_kernel (ha : ∀ k : Fin (Module.finrank ℂ E), a • b ((Module.finBasis ℂ E) k) = 0) : LinearMap.trace ℂ E (p.comp ((Algebra.lsmul ℂ ℂ V a).comp b)) = 0 := by
  rw [window_trace_zero b p a ha]
  exact map_zero (LinearMap.trace ℂ E)

end BMSZ.Theory.LeviExtension.CompactBase
