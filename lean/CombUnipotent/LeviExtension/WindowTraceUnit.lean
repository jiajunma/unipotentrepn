import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Basis-vector computation proves the compressed action is the identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {A V E : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (b : E →ₗ[ℂ] V) (p : V →ₗ[ℂ] E) (a : A)

/-- Basis-vector computation proves the compressed action is the identity. -/
theorem window_trace_unit (hp : ∀ x, p (b x) = x) (ha : ∀ k, a • b ((Module.finBasis ℂ E) k) = b ((Module.finBasis ℂ E) k)) : p.comp ((Algebra.lsmul ℂ ℂ V a).comp b) = LinearMap.id := by
  apply (Module.finBasis ℂ E).ext
  intro k
  change p (a • b ((Module.finBasis ℂ E) k)) = (Module.finBasis ℂ E) k
  rw [ha k]
  exact hp _

end BMSZ.Theory.LeviExtension.CompactBase
