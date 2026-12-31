import CombUnipotent.Annihilator.Coherent

/-! # Weyl displacements and the common kernel of the coroots -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem weyl_difference (w : R.weyl) (μ : B.Weight) :
    w.val μ - μ ∈ Submodule.span ℂ (R.positive : Set B.Weight) := by
  let S := Submodule.span ℂ (R.positive : Set B.Weight)
  let p := fun u : B.Weight ≃ₗ[ℂ] B.Weight ↦
    ∀ ν : B.Weight, u ν - ν ∈ S
  have hw : p w.val := by
    refine Subgroup.closure_induction (motive := fun u _ ↦ p u) ?_ ?_ ?_ ?_ w.prop
    · rintro _ ⟨a, rfl⟩ ν
      rw [R.reflect_apply, show ν - ν (R.coroot a.val) • a.val - ν =
        -(ν (R.coroot a.val) • a.val) by abel]
      exact S.neg_mem (S.smul_mem _ (Submodule.subset_span a.prop))
    · intro ν
      change ν - ν ∈ S
      rw [sub_self]
      exact S.zero_mem
    · intro u v _ _ hu hv ν
      -- Split the displacement at the intermediate weight.
      change u (v ν) - ν ∈ S
      rw [← sub_add_sub_cancel (u (v ν)) (v ν) ν]
      exact S.add_mem (hu (v ν)) (hv ν)
    · intro u _ hu ν
      -- The inverse displacement negates the displacement at the preimage.
      have h := S.neg_mem (hu (u.symm ν))
      rw [u.apply_symm_apply, neg_sub] at h
      exact h
  exact hw μ

theorem fixed_of_zero_pairing (μ : B.Weight)
    (h : ∀ a : R.positive, μ (R.coroot a.val) = 0) (w : R.weyl) :
    w.val μ = μ := by
  refine Subgroup.closure_induction (motive := fun u _ ↦ u μ = μ) ?_ ?_ ?_ ?_ w.prop
  · rintro _ ⟨a, rfl⟩
    rw [R.reflect_apply, h a, zero_smul, sub_zero]
  · rfl
  · intro u v _ _ hu hv
    change u (v μ) = μ
    rw [hv, hu]
  · intro u _ hu
    change u.symm μ = μ
    exact u.injective ((u.apply_symm_apply μ).trans hu.symm)

end BMSZ.Counting.Continuation.AV.Flag.Roots

end
