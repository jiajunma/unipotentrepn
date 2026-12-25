import CombUnipotent.Orbit.ComplexFlags
import CombUnipotent.Orbit.FlagReflection

/-! # The two determinant signs away from the half-dimensional case -/

noncomputable section

namespace BMSZ
open Module LinearMap Orbit ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {P : Submodule ℂ V}

theorem ClassicalSpace.Null.map (hp : C.Null P) {f : V ≃ₗ[ℂ] W}
    (hf : ∀ x y, D.B (f x) (f y) = C.B x y) : D.Null (P.map f.toLinearMap) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (hf _ _).trans (hp _ hx _ hy)

theorem Orbit.Isotropic.map (hp : Isotropic C P) {f : V ≃ₗ[ℂ] V}
    (hf : f ∈ C.realGroup) : Isotropic C (P.map f.toLinearMap) := by
  refine ⟨?_,Null.map hp.null (f := f) hf.1⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,hp.real _ hx,(hf.2 x).symm⟩

variable [FiniteDimensional ℂ V]

theorem ClassicalSpace.dim_perp (C : ClassicalSpace V) (P : Submodule ℂ V) :
    finrank ℂ P + finrank ℂ (C.B.orthogonal P) = finrank ℂ V := by
  rw [BilinForm.finrank_add_finrank_orthogonal (reflexive C) P,
    BilinForm.orthogonal_top_eq_bot C.nondegenerate,inf_bot_eq,finrank_bot,add_zero]

theorem ClassicalSpace.Null.dim_le (hp : C.Null P) : 2 * finrank ℂ P ≤ finrank ℂ V := by
  have ht : P ≤ C.B.orthogonal P := fun _ hy _ hx ↦ hp _ hx _ hy
  have hh := Submodule.finrank_mono ht
  have hr := C.dim_perp P
  omega

theorem ClassicalSpace.anisotropic (he : C.ε = 1) (hn : finrank ℂ V < 2 * finrank ℂ P) :
    ∃ x ∈ P, C.B x x ≠ 0 := by
  by_contra! h
  have hp : C.Null P := by
    intro x hx y hy
    have hh := h _ (P.add_mem hx hy)
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,h x hx,h y hy,C.B_swap x y,
      he,one_mul,add_zero,zero_add] at hh
    exact add_self_eq_zero.mp hh
  exact hn.not_ge hp.dim_le

theorem ClassicalSpace.Null.opposite_det (C : ClassicalSpace V) (P : Submodule ℂ V)
    (he : C.ε = 1) (hn : 2 * finrank ℂ P < finrank ℂ V) :
    ∃ f : V ≃ₗ[ℂ] V, f ∈ C.isometryGroup ∧ LinearMap.det f.toLinearMap = -1 ∧
      ∀ x ∈ P, f x = x := by
  obtain ⟨x,hx,hb⟩ := anisotropic (P := C.B.orthogonal P) he (by have := C.dim_perp P; omega)
  let f := LinearEquiv.ofInvolutive (lineReflection C x) (line_involution hb)
  have h (v w : V) : C.B (f v) w = C.B v (f w) := by
    change C.B (lineReflection C x v) w = C.B v (lineReflection C x w)
    simp only [lineReflection_apply,map_sub,LinearMap.sub_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul]
    rw [C.B_swap w x,he,one_mul]
    ring
  refine ⟨f,fun v w ↦ (h v (f w)).trans (congrArg (C.B v) (line_involution hb w)),
    det_lineReflection hb,fun v hv ↦ ?_⟩
  change lineReflection C x v = v
  simp [lineReflection_apply,hx _ hv]

end BMSZ
