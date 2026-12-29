import CombUnipotent.Annihilator.LayerPair

/-! # Finite generation from one locally finite orbit
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

theorem generated_of_orbit {R G : Type} [Ring R] [Algebra ℂ R]
    (M : Fibre R) (g : G → M.V)
    (hf : (Submodule.span ℂ (Set.range g)).FG)
    (ht : Submodule.span ℂ {x | ∃ (a : R) (k : G), M.d a (g k) = x} = ⊤) :
  Generated M := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, top_unique ?_⟩
  rw [← ht]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, k, rfl⟩
  have hk : g k ∈ Submodule.span ℂ (↑s : Set M.V) := by
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self k)
  generalize g k = x at hk ⊢
  induction hk using Submodule.span_induction with
  | mem y hy =>
    apply Submodule.subset_span
    exact ⟨a, y, hy, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

end BMSZ.Counting.Continuation.AV
