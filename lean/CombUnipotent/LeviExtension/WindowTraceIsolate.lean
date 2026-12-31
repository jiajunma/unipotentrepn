import CombUnipotent.LeviExtension.WindowDensityBasis
import CombUnipotent.LeviExtension.WindowTraceValue
import CombUnipotent.LeviExtension.WindowTraceKernel
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Isolate the j-th trace from one common window element -/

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

/-- Isolate the j-th trace from one common window element. -/
theorem window_trace_isolate (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j))
    (hp : ∀ i x, p i (b i x) = x) (j : ι) :
    ∃ a : A,
      LinearMap.trace ℂ (E j) ((p j).comp ((Algebra.lsmul ℂ ℂ (V j) a).comp (b j))) =
          (Module.finrank ℂ (E j) : ℂ) ∧
        ∀ i : ι, i ≠ j →
          LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))) = 0 := by
  obtain ⟨a, hdiag, hoff⟩ := window_density_basis b h j
  refine ⟨a, ?_, ?_⟩
  · exact window_trace_value (b := b j) (p := p j) (a := a) (hp j) hdiag
  · intro i hi
    exact window_trace_kernel (b := b i) (p := p i) (a := a) (hoff i hi)

end BMSZ.Theory.LeviExtension.CompactBase
