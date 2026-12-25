import CombUnipotent.Orbit.NullComplement

/-! # Comparing the determinant of two maps of isotropic flags -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {P Q R : Submodule ℂ V} {a b : ℂ}
  {F G : Subgroup (V ≃ₗ[ℂ] V)}

def FlagMove (G : Subgroup (V ≃ₗ[ℂ] V)) (P Q : Submodule ℂ V) (a : ℂ) : Prop :=
  ∃ f : V ≃ₗ[ℂ] V, f ∈ G ∧ LinearMap.det f.toLinearMap = a ∧ P.map f.toLinearMap = Q

namespace FlagMove

theorem of_fix {f : V ≃ₗ[ℂ] V} (hf : f ∈ G) (he : LinearMap.det f.toLinearMap = a)
    (hp : ∀ x ∈ P, f x = x) : FlagMove G P P a := by
  refine ⟨f,hf,he,le_antisymm ?_ (fun x hx ↦ ⟨_,hx,hp x hx⟩)⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (hp x hx).symm ▸ hx

theorem id (G : Subgroup (V ≃ₗ[ℂ] V)) (P : Submodule ℂ V) : FlagMove G P P 1 :=
  of_fix (G.one_mem) det_id (fun _ _ ↦ rfl)

theorem mono (h : FlagMove F P Q a) (hfg : F ≤ G) : FlagMove G P Q a := by
  obtain ⟨f,hf,he,hq⟩ := h
  exact ⟨f,hfg hf,he,hq⟩

theorem trans (h : FlagMove G P Q a) (k : FlagMove G Q R b) : FlagMove G P R (b * a) := by
  obtain ⟨f,hf,rfl,rfl⟩ := h
  obtain ⟨g,hg,rfl,rfl⟩ := k
  exact ⟨g*f,G.mul_mem hg hf,det_comp _ _,Submodule.map_comp f.toLinearMap g.toLinearMap P⟩

theorem dim (h : FlagMove G P Q a) : finrank ℂ P = finrank ℂ Q := by
  obtain ⟨f,_,_,rfl⟩ := h
  exact (f.finrank_map_eq P).symm

variable [FiniteDimensional ℂ V]

theorem symm (h : FlagMove G P Q a) (hg : G ≤ C.isometryGroup) : FlagMove G Q P a := by
  obtain ⟨f,hf,rfl,rfl⟩ := h
  have hs := mul_self_eq_one_iff.mpr (det_isometry (hg hf))
  have he : f.symm.toLinearMap ∘ₗ f.toLinearMap = LinearMap.id := by ext; simp
  have hi : LinearMap.det f.symm.toLinearMap * LinearMap.det f.toLinearMap = 1 := by
    rw [← det_comp,he,det_id]
  refine ⟨f⁻¹,G.inv_mem hf,mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hi) (hi.trans hs.symm),?_⟩
  change (P.map f.toLinearMap).map f.symm.toLinearMap = P
  rw [← Submodule.map_comp,he,Submodule.map_id]

theorem signs (h : FlagMove G P Q a) (hg : G ≤ C.isometryGroup) : a = 1 ∨ a = -1 := by
  obtain ⟨f,hf,rfl,_⟩ := h
  exact det_isometry (hg hf)

theorem unique (h : FlagMove C.isometryGroup P Q a) (k : FlagMove C.isometryGroup P Q b)
    (hp : C.Null P) (hd : 2 * finrank ℂ P = finrank ℂ V) : a = b := by
  obtain ⟨f,hf,he,hg⟩ := h.trans (k.symm (C := C) le_rfl)
  have ho : b * a = 1 := he.symm.trans (hp.det_stabilizer hd hf (fun x hx ↦
    hg ▸ (Submodule.mem_map_of_mem hx : f.toLinearMap x ∈ P.map f.toLinearMap)))
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ho)
    (ho.trans (mul_self_eq_one_iff.mpr (k.signs (C := C) le_rfl)).symm)

end FlagMove
end BMSZ.Orbit
