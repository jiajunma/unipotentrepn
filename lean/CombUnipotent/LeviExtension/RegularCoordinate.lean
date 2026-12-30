import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # Scalar coordinates of a regular function -/

namespace BMSZ.Theory.LeviExtension.Effective

/-- The coordinate functional need only be linear on the value space. -/
theorem regular_coordinate {G U : Type} [AddCommGroup U] [Module ℂ U]
    {A : Subalgebra ℂ (G → ℂ)} {x : G → U} (hx : x ∈ regular A U)
    (l : U →ₗ[ℂ] ℂ) : (fun g ↦ l (x g)) ∈ A := by
  unfold regular at hx
  induction hx using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    exact A.algebraMap_mem (l u)
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact A.zero_mem
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply, map_add]
    exact A.add_mem hf hg
  | smul a f _ hf =>
    change (fun g ↦ l (a.val g • f g)) ∈ A
    simp only [map_smul, smul_eq_mul]
    exact A.mul_mem a.prop hf

end BMSZ.Theory.LeviExtension.Effective
