import CombUnipotent.LeviExtension.RegularPost

/-! # Regular sections have uniformly finite Laurent support -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)}

/-- Regular sections have uniformly finite Laurent support. -/
theorem laurent_section_support (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (f : G → W) (hf : f ∈ regular A W) : ∃ t : Finset ℤ, ∀ g : G, ∀ i : ℤ, i ∉ t → e (f g) i = 0 := by
  classical
  unfold regular at hf
  induction hf using Submodule.span_induction with
  | mem x hy =>
      rcases hy with ⟨v, rfl⟩
      refine ⟨(e v).support, ?_⟩
      intro g i hi
      change e v i = 0
      by_contra h
      exact hi (Finsupp.mem_support_iff.mpr h)
  | zero =>
      refine ⟨∅, ?_⟩
      intro g i hi
      simp
  | add x y _ _ ihx ihy =>
      rcases ihx with ⟨tx, htx⟩
      rcases ihy with ⟨ty, hty⟩
      refine ⟨tx ∪ ty, ?_⟩
      intro g i hi
      have hix : i ∉ tx := fun h => hi (Finset.mem_union.mpr (Or.inl h))
      have hiy : i ∉ ty := fun h => hi (Finset.mem_union.mpr (Or.inr h))
      change e (x g + y g) i = 0
      rw [map_add]
      simp [htx g i hix, hty g i hiy]
  | smul a x _ ih =>
      rcases ih with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      intro g i hi
      have hzero : e (x g) i = 0 := ht g i hi
      have hfun : (a • x) g = (a.1 g) • x g := rfl
      rw [hfun, map_smul]
      simp [hzero]

end BMSZ.Theory.LeviExtension.Effective
