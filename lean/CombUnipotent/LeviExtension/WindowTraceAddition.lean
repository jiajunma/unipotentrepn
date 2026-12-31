import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Additivity of the weighted trace sum in the operator argument -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℂ A]
    {V E : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, Module A (V i)] [∀ i, IsScalarTower ℂ A (V i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (b : ∀ i, E i →ₗ[ℂ] V i) (p : ∀ i, V i →ₗ[ℂ] E i)

/-- Additivity of the weighted trace sum in the operator argument. -/
theorem window_trace_addition (c : ι → ℂ) (a d : A) :
    (∑ i, c i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) (a + d)).comp (b i))))) =
      (∑ i, c i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))))) +
        (∑ i, c i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) d).comp (b i))))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hlsmul :
      Algebra.lsmul ℂ ℂ (V i) (a + d) =
        Algebra.lsmul ℂ ℂ (V i) a + Algebra.lsmul ℂ ℂ (V i) d :=
    map_add (Algebra.lsmul ℂ ℂ (V i)) a d
  rw [hlsmul, LinearMap.add_comp, LinearMap.comp_add, map_add, mul_add]

end BMSZ.Theory.LeviExtension.CompactBase
