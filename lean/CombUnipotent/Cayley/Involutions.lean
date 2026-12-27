import CombUnipotent.Cayley.Bases
import CombUnipotent.Classical.HoweTrace

/-! # The real and Cartan involutions on endomorphisms -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Reflection

variable (C : ClassicalSpace V)

def j := C.homJ C

def l := C.d • C.homL C

theorem onto : Function.Surjective C.L := by
  intro x
  exact ⟨C.d • C.L x,by rw [map_smul,C.L_sq,smul_smul,C.d_sq,one_smul]⟩

theorem on_J (u : Module.End ℂ V) (x : V) : j C u (C.J x) = C.J (u x) := C.homJ_apply_J C _ _

theorem on_L (u : Module.End ℂ V) (x : V) : l C u (C.L x) = C.L (u x) := by
  rw [l,LinearMap.smul_apply,LinearMap.smul_apply,C.homL_apply,C.L_sq,map_smul,map_smul,
    smul_smul,C.d_sq,one_smul]

theorem j_sq (u : Module.End ℂ V) : j C (j C u) = u := by
  ext x
  obtain ⟨v,rfl⟩ := C.J_surjective x
  obtain ⟨w,rfl⟩ := C.J_surjective v
  rw [on_J,on_J,C.J_sq,C.J_sq,map_smul]

theorem l_sq (u : Module.End ℂ V) : l C (l C u) = u := by
  ext x
  obtain ⟨v,rfl⟩ := onto C x
  obtain ⟨w,rfl⟩ := onto C v
  rw [on_L,on_L,C.L_sq,C.L_sq,map_smul]

theorem commute (u : Module.End ℂ V) : j C (l C u) = l C (j C u) := by
  ext x
  obtain ⟨v,rfl⟩ := C.J_surjective x
  obtain ⟨w,rfl⟩ := onto C v
  rw [on_J,on_L,C.comm,C.comm,on_L,on_J]

theorem j_fixed (u : Module.End ℂ V) : j C u = u ↔ ∀ x, C.J (u x) = u (C.J x) := by
  refine ⟨fun h x ↦ by rw [← on_J,h],fun h ↦ ?_⟩
  ext x
  obtain ⟨v,rfl⟩ := C.J_surjective x
  rw [on_J,h]

theorem l_fixed (u : Module.End ℂ V) : l C u = u ↔ ∀ x, C.L (u x) = u (C.L x) := by
  refine ⟨fun h x ↦ by rw [← on_L,h],fun h ↦ ?_⟩
  ext x
  obtain ⟨v,rfl⟩ := onto C x
  rw [on_L,h]

end Reflection

end BMSZ.Cayley
