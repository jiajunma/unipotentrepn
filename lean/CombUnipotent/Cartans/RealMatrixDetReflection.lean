import CombUnipotent.Cartans.RealMatrixDetLine

/-! # A compact real reflection in any nonzero orthogonal space -/

noncomputable section

namespace BMSZ.ClassicalSpace
open scoped Classical ComplexConjugate Real

open Analysis.Symplectic.Two Analysis.Symplectic.Two.Inactive
open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (C : ClassicalSpace V)

theorem real_unit_exists (he : C.ε = 1) (hd : C.d = 1) (hn : 0 < finrank ℂ V) :
    ∃ (u : ℂ) (x : V), (u = 1 ∨ u = -1) ∧ RealUnit C u x := by
  let : Nontrivial V := finrank_pos_iff.mp hn
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have hw : ∃ (u : ℂ) (x : V), x ≠ 0 ∧ (u = 1 ∨ u = -1) ∧ C.L x = u • x := by
    by_cases h : C.L v = v
    · exact ⟨1,v,hv,.inl rfl,by rw [one_smul,h]⟩
    exact ⟨-1,C.L v - v,sub_ne_zero.mpr h,.inr rfl,
      by rw [map_sub,C.L_sq,hd,one_smul,neg_smul,one_smul,neg_sub]⟩
  obtain ⟨u,x,hx,hu,hl⟩ := hw
  obtain ⟨y,hy,hj,hy',_⟩ := real_scale hd he 0 (fun _ ↦ (map_zero _).symm)
    hx rfl (sign_real hu) hl
  obtain ⟨z,hz,h⟩ := scale_unit C hy
  exact ⟨u,z • y,hu,by rw [map_smulₛₗ,hz,hj],by rw [map_smul,hy',smul_comm],h⟩

theorem real_reflection (he : C.ε = 1) (hd : C.d = 1) (hn : 0 < finrank ℂ V) :
    ∃ g : C.realGroup, g.val ∈ C.compactGroup ∧ g * g = 1 ∧
      LinearMap.det g.val.toLinearMap = -1 := by
  obtain ⟨u,x,hu,hx⟩ := C.real_unit_exists he hd hn
  obtain ⟨g,hg,h⟩ := hx.reflection hd (sign_real hu)
  have heq : g.val.toLinearMap = phaseLine C x (-1) := LinearMap.ext h
  exact ⟨g,hg,Fock.reflection_squared g hx.unit h,by rw [heq,C.det_phase hx.unit]⟩

theorem orthogonal_det_neg (p q : ℕ) (h : 0 < p + q) :
    ∃ g : (orthogonal p q).realGroup,
      g.val ∈ (orthogonal p q).compactGroup ∧ g*g = 1 ∧
      LinearMap.det g.val.toLinearMap = -1 := by
  apply (orthogonal p q).real_reflection rfl rfl
  rwa [← (orthogonal p q).gradingSignature_sum,orthogonal_signature]

end BMSZ.ClassicalSpace
