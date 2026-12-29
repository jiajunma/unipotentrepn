import CombUnipotent.Orbit.LevelTransport
import CombUnipotent.Orbit.ParabolicCornerOrbit
import CombUnipotent.Orbit.RealFibre

/-!
# The stabilizer H in Appendix A

Take the preimage of the real centralizer on the middle quotient under
the parabolic projection. This describes H without choosing a splitting.
Its orbits on the fixed fibre are exactly conjugacy preserving the axis.
-/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {X Y : Module.End ℂ (U × V × W)}

/-- The subgroup of the real isometry group preserving E and acting
on the perpendicular quotient through the centralizer of N. -/
def stabilizer (C : ClassicalSpace V) (H : ClassicalSpace (U × V × W)) (N : Module.End ℂ V) :
    Subgroup ((U × V × W) ≃ₗ[ℂ] (U × V × W)) where
  carrier := {e | e ∈ H.realGroup ∧ e ∈ fixSpace (axis U V W) ∧
    ∃ g : V ≃ₗ[ℂ] V, Conjugate C C N N g ∧ ∀ u v, (e (u,v,0)).2 = (g v,0)}
  one_mem' := ⟨H.realGroup.one_mem,(fixSpace _).one_mem,
    LinearEquiv.refl ℂ _,⟨Preserves.refl C,fun _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro e d ⟨he,he',g,hg,hm⟩ ⟨hd,hd',f,hf,hl⟩
    refine ⟨H.realGroup.mul_mem he hd,(fixSpace _).mul_mem he' hd',f.trans g,
      hf.trans hg,fun u v ↦ ?_⟩
    change (e (d (u,v,0))).2 = (g (f v),0)
    rw [show d (u,v,0) = ((d (u,v,0)).1,f v,0) from Prod.ext rfl (hl _ _),hm]
  inv_mem' := by
    rintro e ⟨he,he',g,hg,hm⟩
    refine ⟨H.realGroup.inv_mem he,(fixSpace _).inv_mem he',g.symm,hg.symm,fun u v ↦ ?_⟩
    have hx : (u,v,0) - e (0,g.symm v,0) ∈ axis U V W := by
      rw [mem_axis,Prod.snd_sub,hm,g.apply_symm_apply,sub_self]
    have hy := ((fixSpace _).inv_mem he' _).mpr hx
    change e.symm ((u,v,0) - e (0,g.symm v,0)) ∈ axis U V W at hy
    rw [map_sub,e.symm_apply_apply,mem_axis,Prod.snd_sub,sub_eq_zero] at hy
    exact hy

def SameOrbit (C : ClassicalSpace V) (H : ClassicalSpace (U × V × W)) (N : Module.End ℂ V)
    (X Y : Module.End ℂ (U × V × W)) :=
  ∃ e ∈ stabilizer C H N, e.conj X = Y

namespace WittData
variable (Z : WittData C D H)
include Z

theorem over_iff_same (hx : X ∈ fibre C D H N) (hy : Y ∈ fibre C D H N) :
    Over H X Y ↔ SameOrbit C H N X Y := by
  constructor
  · rintro ⟨e,he,hf⟩
    obtain ⟨f,g,k,hd⟩ := Z.diagonal he.toPreserves hf
    obtain ⟨_,A,T,rfl⟩ := hx
    obtain ⟨_,A',T',rfl⟩ := hy
    have ht : e ∈ fixSpace (axis U V W) := mem_fixSpace.mpr fun x hx ↦ by
      rw [← hf]
      exact ⟨x,hx,rfl⟩
    refine ⟨e,⟨⟨he.form,he.real⟩,ht,g,⟨hd.centre,hd.central he⟩,fun u v ↦ ?_⟩,?_⟩
    · exact Prod.ext (hd.middle u v) (by rw [hd.last]; exact map_zero _)
    · apply LinearMap.ext
      intro y
      change e ((assemble C D N A T).block (e.symm y)) = _
      rw [← he.act,e.apply_symm_apply]
  · rintro ⟨e,he,rfl⟩
    exact ⟨e,Conjugate.of_preserves ⟨rfl,rfl,he.1.1,he.1.2⟩ X,fixed_image he.2.1⟩

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem same_fibre (hx : X ∈ fibre C D H N) (h : SameOrbit C H N X Y) :
    Y ∈ fibre C D H N := by
  obtain ⟨e,⟨he,hfix,g,hg,hm⟩,rfl⟩ := h
  have hv : Conjugate H H X (e.conj X) e :=
    Conjugate.of_preserves ⟨rfl,rfl,he.1,he.2⟩ X
  obtain ⟨hx,A,T,rfl⟩ := hx
  have hf (u v) : ((e.conj (assemble C D N A T).block) (u,v,0)).2 = (N v,0) := by
    have h : e.symm (u,v,0) = ((e.symm (u,v,0)).1,g.symm v,0) := by
      have hk := ((stabilizer C H N).inv_mem
        (show e ∈ stabilizer C H N from ⟨he,hfix,g,hg,hm⟩))
      obtain ⟨_,_,a,_,ha⟩ := hk
      have h₁ : e.symm (u,v,0) = ((e.symm (u,v,0)).1,a v,0) := Prod.ext rfl (ha u v)
      have h₂ := congrArg (fun b ↦ (e b).2) h₁
      rw [e.apply_symm_apply,hm] at h₂
      rw [h₁,show a v = g.symm v from g.injective (by rw [g.apply_symm_apply]; exact
        (congrArg Prod.fst h₂).symm)]
    change (e ((assemble C D N A T).block (e.symm (u,v,0)))).2 = _
    rw [h]
    simp only [assemble,block_apply,map_zero,add_zero,hm,← hg.act,g.apply_symm_apply]
  apply Z.fibre_iff.mpr
  refine ⟨hv.realElement hx,?_,fun v ↦ ?_⟩
  · intro u
    change e ((assemble C D N A T).block (e.symm (u,0,0))) = 0
    have h := (hfix (e.symm (u,0,0))).mp (by rw [e.apply_symm_apply]; exact mem_axis.mpr rfl)
    simp [mem_axis.mp h,assemble]
  · rw [mem_axis,Prod.snd_sub,hf,sub_self]

end WittData
end BMSZ.Orbit.Parabolic
