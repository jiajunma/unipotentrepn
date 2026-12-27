import CombUnipotent.Cayley.Frame

/-! # The canonical projection preserves bilinear isometries -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Frame

variable {C : ClassicalSpace V} {p q : Frame C}
  {u v : Module.End ℂ V}

variable [FiniteDimensional ℂ V] {A B : Module.End ℂ V}

theorem adjoint_delta (ha : A ∈ C.g) (hb : B ∈ C.g) (u : Module.End ℂ V) :
    C.bilAdjoint C (delta A B u) = delta B A (C.bilAdjoint C u) := by
  symm
  apply C.bilAdjoint_unique
  intro x y
  simp only [delta_apply,LinearMap.sub_apply,mul_apply_eq_comp,map_sub,C.bilAdjoint_spec]
  rw [eq_neg_of_add_eq_zero_left (hb _ _),eq_neg_of_add_eq_zero_right (ha _ _),
    C.bilAdjoint_spec]
  abel

theorem adjoint_zero (ha : A ∈ C.g) (hb : B ∈ C.g) (hu : delta A B u = 0) :
    delta B A (C.bilAdjoint C u) = 0 := by rw [← adjoint_delta ha hb,hu,map_zero]

theorem Links.adjoint (h : Links p q v) : Links q p (C.bilAdjoint C v) :=
  ⟨adjoint_zero p.h q.h h.h,adjoint_zero p.e q.e h.e,adjoint_zero p.f q.f h.f⟩

theorem Links.isometry (hv : Links p q v) (h : delta p.E q.E u = 0)
    (hd : u - v ∈ range (delta p.E q.E)) (hu : ∀ x y, C.B (u x) (u y) = C.B x y) :
    ∀ x y, C.B (v x) (v y) = C.B x y := by
  have h₁ : C.bilAdjoint C u * u = 1 := by
    ext y
    apply C.form_ext_right
    intro x
    rw [mul_apply_eq_comp,C.bilAdjoint_spec,hu,one_apply_eq_self]
  have h₂ : C.bilAdjoint C u - C.bilAdjoint C v ∈ range (delta q.E p.E) := by
    obtain ⟨a,ha⟩ := hd
    exact ⟨C.bilAdjoint C a,by rw [← adjoint_delta p.e q.e,ha,map_sub]⟩
  have hi : 1 = C.bilAdjoint C v * v := by
    apply (Links.id p).unique (hv.adjoint.comp hv)
    have h₃ := (range (delta p.E p.E)).add_mem
      (compose_left (adjoint_zero p.e q.e h) hd) (compose_right h₂ hv.e)
    rwa [mul_sub,sub_mul,h₁,sub_add_sub_cancel] at h₃
  intro x y
  rw [← C.bilAdjoint_spec]
  change C.B x ((C.bilAdjoint C v * v) y) = _
  rw [← hi,one_apply_eq_self]

end Frame

end BMSZ.Cayley
