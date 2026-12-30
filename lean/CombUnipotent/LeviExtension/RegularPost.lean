import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # Applying a linear map to all the values -/

namespace BMSZ.Theory.LeviExtension.Effective

/-- Linear maps preserve regularity for arbitrary value spaces. -/
theorem regular_post {G U W : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] {A : Subalgebra ℂ (G → ℂ)}
    {x : G → U} (hx : x ∈ regular A U) (L : U →ₗ[ℂ] W) :
    (fun g ↦ L (x g)) ∈ regular A W := by
  unfold regular at hx
  induction hx using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    exact Submodule.subset_span ⟨L u, rfl⟩
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact (regular A W).zero_mem
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply, map_add]
    exact (regular A W).add_mem hf hg
  | smul a f _ hf =>
    change (fun g ↦ L (a.val g • f g)) ∈ regular A W
    simp only [map_smul]
    exact (regular A W).smul_mem a hf

end BMSZ.Theory.LeviExtension.Effective
