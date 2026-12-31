import CombUnipotent.LeviExtension.WindowTraceIsolate
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # A single window element gives the weighted trace sum -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℂ A]
    {V E : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, Module A (V i)] [∀ i, IsScalarTower ℂ A (V i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    [∀ i, IsSimpleModule A (V i)]
    (b : ∀ i, E i →ₗ[ℂ] V i) (p : ∀ i, V i →ₗ[ℂ] E i)

/-- A single window element gives the weighted trace sum. -/
theorem window_trace_weight (j : ι)
    (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j))
    (hp : ∀ i x, p i (b i x) = x) :
    ∃ a : A, ∀ c : ι → ℂ,
      (∑ i, c i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))))) =
        c j * (Module.finrank ℂ (E j) : ℂ) := by
  obtain ⟨a, hdiag, hoff⟩ := window_trace_isolate (b := b) (p := p) h hp j
  refine ⟨a, fun c => ?_⟩
  rw [Finset.sum_eq_single j]
  · rw [hdiag]
  · intro i _ hij
    rw [hoff i hij, mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

end BMSZ.Theory.LeviExtension.CompactBase
