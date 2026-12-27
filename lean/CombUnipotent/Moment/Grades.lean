import CombUnipotent.Moment.Space

/-! # Linear changes of coordinates preserving the two grades -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Space

variable {ε d : ℂ} {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

variable (C : Space ε d V) (D : Space ε d W)

theorem pieces : IsCompl (eigenspace C.S 1) (eigenspace C.S (-1)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    rw [mem_eigenspace_iff,one_smul] at hx
    rw [mem_eigenspace_iff,neg_one_smul] at hy
    have hz : (2 : ℂ) • x = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (hx.symm.trans hy)
    exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro x
    refine ⟨(2 : ℂ)⁻¹ • (x + C.S x),(2 : ℂ)⁻¹ • (x - C.S x),?_,?_,?_⟩
    · apply Submodule.smul_mem
      rw [mem_eigenspace_iff,map_add,C.inv,one_smul,add_comm]
    · apply Submodule.smul_mem
      rw [mem_eigenspace_iff,map_sub,C.inv,neg_one_smul,neg_sub]
    · rw [← smul_add,add_add_sub_cancel,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

def assemble := Submodule.prodEquivOfIsCompl _ _ C.pieces

theorem grade_pair (x : eigenspace C.S 1) (y : eigenspace C.S (-1)) :
    C.S (C.assemble (x,y)) = C.assemble (x,-y) := by
  change C.S (x.val + y.val) = x.val + -y.val
  rw [map_add,mem_eigenspace_iff.mp x.prop,mem_eigenspace_iff.mp y.prop,one_smul,neg_one_smul]

theorem dim_total [FiniteDimensional ℂ V] : C.dim 1 + C.dim (-1) = finrank ℂ V :=
  Submodule.finrank_add_eq_of_isCompl C.pieces

theorem linear [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hp : C.dim 1 = D.dim 1) (hn : C.dim (-1) = D.dim (-1)) :
    ∃ f : V ≃ₗ[ℂ] W, ∀ x, D.S (f x) = f (C.S x) := by
  let p : eigenspace C.S 1 ≃ₗ[ℂ] eigenspace D.S 1 := LinearEquiv.ofFinrankEq _ _ hp
  let n : eigenspace C.S (-1) ≃ₗ[ℂ] eigenspace D.S (-1) := LinearEquiv.ofFinrankEq _ _ hn
  refine ⟨C.assemble.symm.trans ((p.prodCongr n).trans D.assemble),?_⟩
  intro v
  obtain ⟨⟨x,y⟩,rfl⟩ := C.assemble.surjective v
  simp only [C.grade_pair,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.prodCongr_apply,map_neg,D.grade_pair]

theorem Isometry.dim_eq {C : Space ε d V} {D : Space ε d W} {f : V ≃ₗ[ℂ] W}
    (h : C.Isometry D f) (a : ℂ) : C.dim a = D.dim a := by
  have hm : ∀ x, x ∈ eigenspace C.S a ↔ f x ∈ eigenspace D.S a := by
    intro x
    rw [mem_eigenspace_iff,mem_eigenspace_iff,h.grade,← map_smul,f.injective.eq_iff]
  exact (f.submoduleMap _).finrank_eq.trans (congrArg (fun P : Submodule ℂ W ↦ finrank ℂ P)
    (show (eigenspace C.S a).map f.toLinearMap = eigenspace D.S a by
      ext w
      obtain ⟨x,rfl⟩ := f.surjective w
      rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,hm]))

end Space

end BMSZ.Moment
