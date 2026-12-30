import CombUnipotent.LeviExtension.EffectiveAmbient
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The space spanned by the values of one regular function -/

namespace BMSZ.Theory.LeviExtension.Effective
open Module Submodule

variable {G U : Type} [AddCommGroup U] [Module ℂ U]
    {A : Subalgebra ℂ (G → ℂ)} {x : G → U}

/-- A regular function has a finite-dimensional span of values, even
for an infinite-dimensional target. -/
theorem regular_finite_values (hx : x ∈ regular A U) :
    FiniteDimensional ℂ (span ℂ (Set.range x)) := by
  unfold regular at hx
  induction hx using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    apply Submodule.finiteDimensional_of_le (S₂ := span ℂ ({u} : Set U))
    exact span_le.mpr fun _ ⟨_, e⟩ ↦ e ▸ subset_span (Set.mem_singleton u)
  | zero =>
    apply Submodule.finiteDimensional_of_le (S₂ := (⊥ : Submodule ℂ U))
    exact span_le.mpr fun _ ⟨_, e⟩ ↦ e ▸ Submodule.zero_mem _
  | add f g _ _ hf hg =>
    apply Submodule.finiteDimensional_of_le
      (S₂ := span ℂ (Set.range f) ⊔ span ℂ (Set.range g))
    apply span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Submodule.add_mem_sup (subset_span (Set.mem_range_self k))
      (subset_span (Set.mem_range_self k))
  | smul a f _ hf =>
    apply Submodule.finiteDimensional_of_le (S₂ := span ℂ (Set.range f))
    apply span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ (a.val k) (subset_span (Set.mem_range_self k))

end BMSZ.Theory.LeviExtension.Effective
