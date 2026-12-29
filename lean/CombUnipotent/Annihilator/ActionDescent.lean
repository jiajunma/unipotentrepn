import CombUnipotent.Annihilator.Blocks

/-! # Descending the action of a generated character algebra -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module
open scoped Classical

variable {V W A F : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Ring A] [Algebra ℂ A]

theorem descend_generator (c : V →ₗ[ℂ] W) (a : A →ₐ[ℂ] Module.End ℂ W)
    (x : F → A) (t : F → Module.End ℂ V) (h : ∀ f v, c (t f v) = a (x f) (c v))
    {y : A} (hy : y ∈ Algebra.adjoin ℂ (Set.range x)) :
    ∃ u : Module.End ℂ V, ∀ v, c (u v) = a y (c v) := by
  induction hy using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨f,rfl⟩ := hr
    exact ⟨t f,h f⟩
  | algebraMap z =>
    refine ⟨z • 1,fun v ↦ ?_⟩
    rw [LinearMap.smul_apply,one_apply_eq_self,map_smul,AlgHom.commutes]
    rfl
  | add r s _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨w,hw⟩ := jh
    exact ⟨u+w,fun v ↦ by rw [LinearMap.add_apply,map_add,hu,hw,map_add,LinearMap.add_apply]⟩
  | mul r s _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨w,hw⟩ := jh
    exact ⟨u*w,fun v ↦ by rw [mul_apply_eq_comp,hu,hw,map_mul,mul_apply_eq_comp]⟩

theorem action_descent (c : V →ₗ[ℂ] W) (hc : Function.Injective c)
    (a : A →ₐ[ℂ] Module.End ℂ W) (x : F → A) (t : F → Module.End ℂ V)
    (h : ∀ f v, c (t f v) = a (x f) (c v)) :
    ∃ d : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] Module.End ℂ V,
      ∀ f, d ⟨x f,Algebra.subset_adjoin (Set.mem_range_self f)⟩ = t f := by
  let S := Algebra.adjoin ℂ (Set.range x)
  choose d hd using fun y : S ↦ descend_generator c a x t h y.prop
  let p : S →ₐ[ℂ] Module.End ℂ V := {
    toFun := d
    map_one' := LinearMap.ext fun v ↦ hc (by
      rw [hd,Subalgebra.coe_one,map_one,one_apply_eq_self,one_apply_eq_self])
    map_zero' := LinearMap.ext fun v ↦ hc (by
      rw [hd,Subalgebra.coe_zero,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,map_zero])
    map_mul' := fun r s ↦ LinearMap.ext fun v ↦ hc (by
      rw [hd,Subalgebra.coe_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hd,hd])
    map_add' := fun r s ↦ LinearMap.ext fun v ↦ hc (by
      rw [hd,Subalgebra.coe_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hd,hd])
    commutes' := fun z ↦ LinearMap.ext fun v ↦ hc (by
      rw [hd,Subalgebra.coe_algebraMap,AlgHom.commutes]
      exact (map_smul c z v).symm) }
  refine ⟨p,fun f ↦ LinearMap.ext fun v ↦ hc ?_⟩
  exact (hd ⟨x f,Algebra.subset_adjoin (Set.mem_range_self f)⟩ v).trans (h f v).symm

end BMSZ.Counting.Continuation.AV
