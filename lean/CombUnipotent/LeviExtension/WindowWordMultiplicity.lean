import CombUnipotent.LeviExtension.WindowTraceMultiplicity
import CombUnipotent.LeviExtension.WindowWordSpan

/-! # Detect every simple multiplicity from compressed traces tested on ordered products -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℂ A]
    {V E : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, Module A (V i)] [∀ i, IsScalarTower ℂ A (V i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    [∀ i, IsSimpleModule A (V i)] [∀ i, Nontrivial (E i)]
    (b : ∀ i, E i →ₗ[ℂ] V i) (p : ∀ i, V i →ₗ[ℂ] E i)
    {K : Type} [Group K] (U : Subalgebra ℂ A) (r : K →* A)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Detect every simple multiplicity from compressed traces tested on ordered products. -/
theorem window_word_multiplicity
    (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j))
    (hp : ∀ i x, p i (b i x) = x)
    (hc : ∀ k : K, ∀ u : U, r k * (u : A) * r k⁻¹ ∈ U)
    (hg : Algebra.adjoin ℂ ((U : Set A) ∪ Set.range r) = ⊤)
    (c d : ι → ℕ)
    (ht : ∀ (u : U) (k : K),
      (∑ i, (c i : ℂ) * LinearMap.trace ℂ (E i)
        ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) ((u : A) * r k)).comp (b i)))) =
      (∑ i, (d i : ℂ) * LinearMap.trace ℂ (E i)
        ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) ((u : A) * r k)).comp (b i))))) :
    c = d := by
  refine window_trace_multiplicity (b := b) (p := p) h hp
    (Set.range (fun z : U × K ↦ (z.1 : A) * r z.2))
    (window_word_span (U := U) (r := r) hc hg) c d ?_
  rintro a ⟨z, rfl⟩
  exact ht z.1 z.2

end BMSZ.Theory.LeviExtension.CompactBase
