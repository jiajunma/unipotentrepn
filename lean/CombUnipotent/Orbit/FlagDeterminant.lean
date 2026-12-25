import CombUnipotent.Orbit.ExactDeterminant

/-! # The determinant on stabilizers of complex maximal half-dimensional flags -/

noncomputable section

namespace BMSZ.ClassicalSpace
open Module LinearMap Orbit

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {f : V ≃ₗ[ℂ] V}

/-- Complex isotropy without a reality condition. -/
def Null (C : ClassicalSpace V) (P : Submodule ℂ V) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, C.B x y = 0

variable [FiniteDimensional ℂ V]

theorem det_isometry (hf : f ∈ C.isometryGroup) :
    LinearMap.det f.toLinearMap = 1 ∨ LinearMap.det f.toLinearMap = -1 := by
  let e := C.B.toDual C.nondegenerate
  have ht : f.toLinearMap.dualMap ∘ₗ (e.toLinearMap ∘ₗ f.toLinearMap ∘ₗ e.symm.toLinearMap) =
      LinearMap.id := by
    ext x y
    obtain ⟨x,rfl⟩ := e.surjective x
    simp only [comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,id_apply,dualMap_apply]
    exact hf x y
  have he := congrArg LinearMap.det ht
  rw [det_comp,det_dualMap,det_conj,det_id] at he
  exact mul_self_eq_one_iff.mp he

theorem Null.det_stabilizer (hp : C.Null P) (hd : 2 * finrank ℂ P = finrank ℂ V)
    (hf : f ∈ C.isometryGroup) (hs : ∀ x ∈ P, f x ∈ P) : LinearMap.det f.toLinearMap = 1 := by
  let π := P.subtype.dualMap ∘ₗ (C.B.toDual C.nondegenerate).toLinearMap
  have hπ : Function.Surjective π :=
    (dualMap_surjective_of_injective P.subtype_injective).comp (C.B.toDual C.nondegenerate).surjective
  have hk : ker π = P := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx; rw [mem_ker]; ext y
      exact hp x hx y y.prop
    · have ht := π.finrank_range_add_finrank_ker
      rw [range_eq_top.mpr hπ,finrank_top,Subspace.dual_finrank_eq] at ht
      omega
  let A := f.toLinearMap.restrict hs
  have ht : LinearMap.det f.toLinearMap * LinearMap.det A.dualMap = LinearMap.det A := by
    apply det_exact π hπ hk _ _ _ (fun _ ↦ rfl)
    intro x; ext y
    exact hf x y
  have hi : Function.Injective A := fun _ _ he ↦ Subtype.ext (f.injective (congrArg Subtype.val he))
  have hn : LinearMap.det A ≠ 0 := by
    intro h
    exact (range_lt_top_of_det_eq_zero h).ne
      (range_eq_top.mpr (injective_iff_surjective.mp hi))
  rw [det_dualMap] at ht
  exact mul_right_cancel₀ hn (ht.trans (one_mul _).symm)

/-- For d = -1 the positive grade is itself a complex maximal
isotropic flag, so every element of complex K has determinant one. -/
theorem det_complexK (hd : C.d = -1) (hf : f ∈ C.complexK) : LinearMap.det f.toLinearMap = 1 := by
  let P := Module.End.eigenspace C.S 1
  have hn : C.Null P := fun _ hx _ hy ↦ C.B_zero_of_grades hx hy (by norm_num [hd])
  have hr : 2 * C.gradingSignature.1 = finrank ℂ V := by
    have he := C.gradingSignature_eq_of_d_neg hd
    have ht := C.gradingSignature_sum
    omega
  apply hn.det_stabilizer hr hf.1
  intro x hx
  rw [Module.End.mem_eigenspace_iff,(C.mem_complexK.mp hf).2,Module.End.mem_eigenspace_iff.mp hx,
    map_smul]

end BMSZ.ClassicalSpace
