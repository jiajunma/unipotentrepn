import CombUnipotent.LeviExtension.WindowTraceSpan
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Trace identities extend from a spanning set -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℂ A]
    {V E : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, Module A (V i)] [∀ i, IsScalarTower ℂ A (V i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (b : ∀ i, E i →ₗ[ℂ] V i) (p : ∀ i, V i →ₗ[ℂ] E i)

/-- Trace identities extend from a spanning set. -/
theorem window_trace_extend (c d : ι → ℂ) (S : Set A)
    (hS : Submodule.span ℂ S = ⊤)
    (h : ∀ a ∈ S,
      (∑ i, c i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))))) =
        (∑ i, d i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i)))))
    ) :
    ∀ (a : A),
      (∑ i, c i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))))) =
        (∑ i, d i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))))) := by
  intro a
  exact window_trace_span b p c d S h a (by rw [hS]; exact Submodule.mem_top)

end BMSZ.Theory.LeviExtension.CompactBase
