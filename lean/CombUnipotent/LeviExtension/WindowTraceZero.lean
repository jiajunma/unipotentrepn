import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The compressed endomorphism vanishes on a finite basis -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {A V E : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (b : E →ₗ[ℂ] V) (p : V →ₗ[ℂ] E) (a : A)

/-- The compressed endomorphism vanishes on a finite basis. -/
theorem window_trace_zero
    (ha : ∀ k : Fin (Module.finrank ℂ E), a • b ((Module.finBasis ℂ E) k) = 0) :
    p.comp ((Algebra.lsmul ℂ ℂ V a).comp b) = 0 := by
  apply (Module.finBasis ℂ E).ext
  intro k
  change p (a • b ((Module.finBasis ℂ E) k)) = 0
  rw [ha k]
  exact map_zero p

end BMSZ.Theory.LeviExtension.CompactBase
