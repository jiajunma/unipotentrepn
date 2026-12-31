import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Scalar factors pass through the left action, trace, and finite sum -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℂ A]
    {V E : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, Module A (V i)] [∀ i, IsScalarTower ℂ A (V i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (b : ∀ i, E i →ₗ[ℂ] V i) (p : ∀ i, V i →ₗ[ℂ] E i)

/-- Scalar factors pass through the left action, trace, and finite sum. -/
theorem window_trace_scalar (c : ι → ℂ) (z : ℂ) (a : A) : (∑ i, c i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) (z • a)).comp (b i))))) = z * (∑ i, c i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))))) := by
  classical
  have hpoint (i : ι) :
      LinearMap.trace ℂ (E i)
          ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) (z • a)).comp (b i))) =
        z * LinearMap.trace ℂ (E i)
          ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))) := by
    have h := map_smul (Algebra.lsmul ℂ ℂ (V i)) z a
    rw [h, LinearMap.smul_comp, LinearMap.comp_smul, map_smul, smul_eq_mul]
  calc
    _ = ∑ i, z * (c i * (LinearMap.trace ℂ (E i)
          ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hpoint i]
      ring
    _ = _ := by
      rw [Finset.mul_sum]

end BMSZ.Theory.LeviExtension.CompactBase
