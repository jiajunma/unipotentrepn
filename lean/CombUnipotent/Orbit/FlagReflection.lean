import CombUnipotent.Orbit.FlagDeterminant
import CombUnipotent.Orbit.Reflections

/-! # Orientation-reversing isometries in the real orthogonal group -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Hermitian

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {t : V}

theorem det_lineReflection (hn : C.B t t ≠ 0) :
    LinearMap.det (lineReflection C t) = -1 := by
  let π : V →ₗ[ℂ] ℂ := C.B.flip t
  have hs : Function.Surjective π := fun z ↦ ⟨(z / C.B t t) • t,
    by rw [map_smul,smul_eq_mul]; exact div_mul_cancel₀ z hn⟩
  have ha (x : ker π) : lineReflection C t x = x := by
    have hh : C.B x t = 0 := mem_ker.mp x.prop
    simp [lineReflection_apply,hh]
  have hb (x : V) : (-LinearMap.id : ℂ →ₗ[ℂ] ℂ) (π (lineReflection C t x)) = π x := by
    change -C.B (lineReflection C t x) t = C.B x t
    rw [lineReflection_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,div_mul_cancel₀ _ hn]
    ring
  have hh := det_exact π hs rfl (lineReflection C t) LinearMap.id (-LinearMap.id) ha hb
  rw [det_ring,LinearMap.neg_apply,id_apply,det_id,mul_neg_one] at hh
  exact neg_eq_iff_eq_neg.mp hh

/-- A real anisotropic line can always be chosen in a nonzero real
orthogonal space, even for an indefinite form. -/
theorem real_anisotropic (he : C.ε = 1) (hd : C.d = 1) (hn : 0 < finrank ℂ V) :
    ∃ x, C.J x = x ∧ C.B x x ≠ 0 := by
  have hj : JSquare false C.J := JSquare.of_classical (by rw [he,hd,mul_one]; rfl)
  obtain ⟨a,ha,hp⟩ : ∃ a : ℂ, (a = 1 ∨ a = -1) ∧
      0 < finrank ℂ (Module.End.eigenspace C.S a) := by
    have hr := C.gradingSignature_sum
    by_cases hh : 0 < C.gradingSignature.1
    · exact ⟨1,Or.inl rfl,hh⟩
    · exact ⟨-1,Or.inr rfl,show 0 < C.gradingSignature.2 by omega⟩
  have hh : starRingEnd ℂ a = a := by rcases ha with rfl|rfl <;> simp
  obtain ⟨x,hx,hf,hu⟩ := C.metric_pos.fixed hp (stable_grade hd hh) hj C.J_unit
  refine ⟨x,hf,fun h ↦ ?_⟩
  change C.B (C.L x) (C.J x) = 1 at hu
  rw [hf,C.L_eq_phase_S,Module.End.mem_eigenspace_iff.mp hx,BilinForm.smul_left,
    BilinForm.smul_left,h,mul_zero,mul_zero] at hu
  exact zero_ne_one hu

theorem Isotropic.middle_rank (hp : Isotropic C P) :
    finrank ℂ (middle C P) + 2 * finrank ℂ P = finrank ℂ V := by
  have ht := C.gradingSignature_sum
  rw [hp.signature] at ht
  have hr := hp.adapted.space.gradingSignature_sum
  simp only [Prod.fst_add,Prod.snd_add] at ht
  omega

theorem Isotropic.opposite_det (hp : Isotropic C P) (he : C.ε = 1) (hd : C.d = 1)
    (hn : 2 * finrank ℂ P < finrank ℂ V) :
    ∃ f : V ≃ₗ[ℂ] V, f ∈ C.realGroup ∧ LinearMap.det f.toLinearMap = -1 ∧
      ∀ x ∈ P, f x = x := by
  obtain ⟨x,hx,hb⟩ := real_anisotropic (C := hp.adapted.space) he hd (by
    have := hp.middle_rank; omega)
  have hj : C.J x = x := congrArg Subtype.val hx
  have hn' : C.B x x ≠ 0 := hb
  have h := line_centralizes he (zeroReal C).skew (show (0 : Module.End ℂ V) x = 0 from rfl) hj hn'
  refine ⟨_,h.1,det_lineReflection hn',fun v hv ↦ ?_⟩
  change lineReflection C x v = v
  have hz : C.B v x = 0 := middle_le C P x.prop _ hv
  simp [lineReflection_apply,hz]

end BMSZ.Orbit
