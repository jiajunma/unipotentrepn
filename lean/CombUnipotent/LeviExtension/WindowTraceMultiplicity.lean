import CombUnipotent.LeviExtension.WindowTraceExtend
import CombUnipotent.LeviExtension.WindowTraceWeight

/-! # Recover all nonnegative integral multiplicities from compressed traces on a spanning family of operators -/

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

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Recover all nonnegative integral multiplicities from compressed traces on a spanning family of operators. -/
theorem window_trace_multiplicity
    (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j))
    (hp : ∀ i x, p i (b i x) = x)
    (S : Set A) (hS : Submodule.span ℂ S = ⊤) (c d : ι → ℕ)
    (ht : ∀ a ∈ S,
      (∑ i, (c i : ℂ) * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i))))) =
      (∑ i, (d i : ℂ) * (LinearMap.trace ℂ (E i) ((p i).comp ((Algebra.lsmul ℂ ℂ (V i) a).comp (b i)))))) :
    c = d := by
  have hext := window_trace_extend b p (fun i ↦ (c i : ℂ)) (fun i ↦ (d i : ℂ)) S hS ht
  funext j
  obtain ⟨a, ha⟩ := window_trace_weight b p j h hp
  have hj : (c j : ℂ) * (Module.finrank ℂ (E j) : ℂ) =
      (d j : ℂ) * (Module.finrank ℂ (E j) : ℂ) := by
    rw [← ha (fun i ↦ (c i : ℂ)), ← ha (fun i ↦ (d i : ℂ))]
    exact hext a
  have hpos : 0 < Module.finrank ℂ (E j) := Module.finrank_pos
  have hfac : (Module.finrank ℂ (E j) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  have hcast : (c j : ℂ) = (d j : ℂ) := mul_right_cancel₀ hfac hj
  exact Nat.cast_injective hcast

end BMSZ.Theory.LeviExtension.CompactBase
