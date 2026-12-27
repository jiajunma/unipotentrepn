import CombUnipotent.Analysis.IntegralPolarReflect

/-! # Grading and bilinear form of the local reflection formula -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f g : V →ₗ[ℂ] W}

namespace Reflect.Valid
variable [FiniteDimensional ℂ V] {u : Module.End ℂ V} (h : Valid C D u f g)

include h

theorem solution (y : W) :
    ∃ x, C.bilAdjoint D (f+g) (f x) = C.bilAdjoint D (f+g) y ∧
      reflect C D u f g y = (f+g) x - y := by
  let A := pivot C D u f g
  let v := u (C.bilAdjoint D (f+g) y)
  refine ⟨(LinearMap.det A)⁻¹ • adj A v,?_,?_⟩
  · rw [← h.equation,map_smul (pivot C D u f g)]
    change C.momentLeft D f ((LinearMap.det A)⁻¹ • ((A * adj A) v)) = _
    rw [mul_adj,LinearMap.smul_apply,inv_smul_smul₀ h.good]
    exact h.project _
  rw [reflect,LinearMap.smul_apply,numerator,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_sub,inv_smul_smul₀ h.good,map_smul]
  rfl

theorem given {x : V} {y : W} (he : C.bilAdjoint D (f+g) (f x) = C.bilAdjoint D (f+g) y) :
    reflect C D u f g y = (f+g) x - y := by
  obtain ⟨v,hv,hy⟩ := h.solution y
  have hx := h.unique (x := v - x) (by rw [map_sub,map_sub,hv,he,sub_self])
  rwa [map_sub,sub_eq_zero,← sub_left_inj (a := y),← hy] at hx

theorem agrees (x : V) : reflect C D u f g (f x) = g x := by
  rw [h.given (x := x) rfl,LinearMap.add_apply,add_sub_cancel_left]

theorem grades (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D) (hg : g ∈ C.polarization D)
    (y : W) : D.S (reflect C D u f g y) = reflect C D u f g (D.S y) := by
  have hr := (C.polarization D).add_mem hf hg
  obtain ⟨x,hx,hy⟩ := h.solution y
  have he : C.bilAdjoint D (f+g) (f (-C.S x)) = C.bilAdjoint D (f+g) (D.S y) := by
    rw [map_neg,← (C.mem_polarization_iff D hd f).mp hf,
      ← (C.mem_polarization_iff_adjoint D hd (f+g)).mp hr,
      ← (C.mem_polarization_iff_adjoint D hd (f+g)).mp hr,hx]
  rw [hy,h.given he,map_sub,(C.mem_polarization_iff D hd (f+g)).mp hr,map_neg]

theorem bilinear (y z : W) :
    D.B (reflect C D u f g y) (reflect C D u f g z) = D.B y z := by
  obtain ⟨x,hx,hy⟩ := h.solution y
  obtain ⟨w,hw,hz⟩ := h.solution z
  have ha : D.B ((f+g) x) z = D.B ((f+g) x) (f w) := by
    rw [← C.bilAdjoint_spec,← C.bilAdjoint_spec,hw]
  have hb : D.B y ((f+g) w) = D.B (f x) ((f+g) w) := by
    rw [D.B_swap ((f+g) w) y,D.B_swap ((f+g) w) (f x),← C.bilAdjoint_spec,← C.bilAdjoint_spec,hx]
  have hc : D.B (f x) (f w) = D.B (g x) (g w) := by
    rw [← C.bilAdjoint_spec,← C.bilAdjoint_spec]
    exact congrArg (C.B x) (DFunLike.congr_fun h.same w)
  rw [hy,hz,map_sub D.B,LinearMap.sub_apply,map_sub,map_sub,ha,hb]
  simp only [LinearMap.add_apply,map_add,hc]
  ring

theorem isometry [FiniteDimensional ℂ W] (hd : C.IsHoweDual D)
    (hf : f ∈ C.polarization D) (hg : g ∈ C.polarization D) :
    ∃ i ∈ D.complexK, i.toLinearMap = reflect C D u f g ∧ ∀ x, i (f x) = g x := by
  have hi : Function.Injective (reflect C D u f g) := by
    intro y z he
    apply D.form_ext_right
    intro x
    rw [← h.bilinear x y,← h.bilinear x z,he]
  let i := LinearEquiv.ofInjectiveEndo _ hi
  refine ⟨i,⟨h.bilinear,?_⟩,rfl,h.agrees⟩
  intro x
  change D.L (reflect C D u f g x) = reflect C D u f g (D.L x)
  rw [D.L_eq_phase_S,D.L_eq_phase_S,h.grades hd hf hg,map_smul]

end Reflect.Valid

end BMSZ.ClassicalSpace.PolarOrbit
