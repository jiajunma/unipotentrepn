import CombUnipotent.LeviExtension.WindowTraceAddition
import CombUnipotent.LeviExtension.WindowTraceScalar
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Weighted traces extend by linearity to the span -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℂ A]
    {V E : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, Module A (V i)] [∀ i, IsScalarTower ℂ A (V i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (b : ∀ i, E i →ₗ[ℂ] V i) (p : ∀ i, V i →ₗ[ℂ] E i)

/-- Weighted traces extend by linearity to the span. -/
theorem window_trace_span (c d : ι → ℂ) (S : Set A)
    (h : ∀ a ∈ S, (∑ i, c i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))))) = (∑ i, d i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i)))))) :
    ∀ a ∈ Submodule.span ℂ S, (∑ i, c i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))))) = (∑ i, d i * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))))) := by
  let F : (ι → ℂ) → A → ℂ := fun e a =>
    ∑ i, e i * (LinearMap.trace ℂ (E i)
      ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))))
  have hFzero (e : ι → ℂ) : F e 0 = 0 := by
    have hs := window_trace_scalar (b := b) (p := p) (c := e)
      (z := (0 : ℂ)) (a := (0 : A))
    change F e ((0 : ℂ) • (0 : A)) = (0 : ℂ) * F e 0 at hs
    simpa only [zero_smul, zero_mul] using hs
  intro a ha
  change F c a = F d a
  refine Submodule.span_induction (motive := fun x _ => F c x = F d x) ?_ ?_ ?_ ?_ ha
  · intro x hx
    exact h x hx
  · rw [hFzero c, hFzero d]
  · intro x y _ _ hx hy
    calc
      F c (x + y) = F c x + F c y :=
        window_trace_addition (b := b) (p := p) (c := c) (a := x) (d := y)
      _ = F d x + F d y := by rw [hx, hy]
      _ = F d (x + y) :=
        (window_trace_addition (b := b) (p := p) (c := d) (a := x) (d := y)).symm
  · intro r x _ hx
    calc
      F c (r • x) = r * F c x :=
        window_trace_scalar (b := b) (p := p) (c := c) (z := r) (a := x)
      _ = r * F d x := by rw [hx]
      _ = F d (r • x) :=
        (window_trace_scalar (b := b) (p := p) (c := d) (z := r) (a := x)).symm

end BMSZ.Theory.LeviExtension.CompactBase
