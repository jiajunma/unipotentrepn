import CombUnipotent.Symmetric.MarkedComplexify

/-! # Intersecting the complex span of a real vector subspace with a real form -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Complexification

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L]
  {R : LieSubalgebra ℝ L} (A : Submodule ℝ L) (hA : ∀ x ∈ A, x ∈ R)

include hA in
theorem span_parts {x : L} (hx : x ∈ Submodule.span ℂ (A : Set L)) :
    ∃ u v : R, u.val ∈ A ∧ v.val ∈ A ∧ mix u v = x := by
  induction hx using Submodule.span_induction with
  | mem x h => exact ⟨⟨x, hA x h⟩, 0, h, A.zero_mem, mix_real _⟩
  | zero => exact ⟨0, 0, A.zero_mem, A.zero_mem, mix_real _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, v, hu, hv, rfl⟩ := hx
    obtain ⟨p, q, hp, hq, rfl⟩ := hy
    exact ⟨u + p, v + q, A.add_mem hu hp, A.add_mem hv hq, (mix_add u v p q).symm⟩
  | smul c x _ hx =>
    obtain ⟨u, v, hu, hv, rfl⟩ := hx
    exact ⟨c.re • u - c.im • v, c.im • u + c.re • v,
      A.sub_mem (A.smul_mem _ hu) (A.smul_mem _ hv),
      A.add_mem (A.smul_mem _ hu) (A.smul_mem _ hv), (mix_smul c u v).symm⟩

include hA in
theorem span_real_iff (hr : IsForm R) {x : L} (hx : x ∈ R) :
    x ∈ Submodule.span ℂ (A : Set L) ↔ x ∈ A := by
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.subset_span h⟩
  obtain ⟨u, v, hu, _, he⟩ := span_parts A hA h
  have eq := (hr.unique (he.trans (mix_real (⟨x, hx⟩ : R)).symm)).1
  have heq : u.val = x := congrArg Subtype.val eq
  exact heq ▸ hu

end BMSZ.Counting.Symmetric.Marked.Cartan
