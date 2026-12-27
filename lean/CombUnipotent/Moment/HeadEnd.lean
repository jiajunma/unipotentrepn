import CombUnipotent.Moment.HeadForm

/-! # Identifying a graded string head with the corresponding kernel-end quotient -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

namespace Homogeneous

variable {C : ClassicalSpace V} {T : Module.End ℂ V} {n : ℕ} {P : Submodule ℂ V}
  (h : Homogeneous C T n P)

include h in
theorem at_end (x : P) : (T^n) x.val ∈ level T n := by
  refine ⟨?_,⟨x.val,rfl⟩⟩
  change T ((T^n) x.val) = 0
  rw [← mul_apply_eq_comp,← pow_succ']
  exact h.basis.le x.prop

theorem at_end_grade (a : ℂ) (x : eigenspace h.involution a) :
    (T^n) x.val.val ∈ C.kernelEnd T n a := by
  refine ⟨⟨(h.at_end x.val).1,mem_eigenspace_iff.mpr ?_⟩,(h.at_end x.val).2⟩
  change C.S ((T^n) x.val.val) = _
  rw [← h.intertwine,mem_eigenspace_iff.mp x.prop,Submodule.coe_smul_of_tower,map_smul]

def toEnd (a : ℂ) : eigenspace h.involution a →ₗ[ℂ] C.kernelEnd T n a :=
  (((T^n) ∘ₗ P.subtype) ∘ₗ (eigenspace h.involution a).subtype).codRestrict _
    (h.at_end_grade a)

def toPiece (a : ℂ) : eigenspace h.involution a →ₗ[ℂ] C.kernelEndPiece T n a :=
  Submodule.mkQ _ ∘ₗ h.toEnd a

theorem toPiece_injective (a : ℂ) : Function.Injective (h.toPiece a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hy := (Submodule.Quotient.mk_eq_zero _).mp hx
  change (T^n) x.val.val ∈ C.kernelEnd T (n+1) a at hy
  exact Subtype.ext (Subtype.ext
    (Submodule.disjoint_def.mp h.basis.disjoint _ ⟨hy.1.1,hy.2⟩ x.val.prop))

include h in
theorem unique_head (x : P) (hx : (T^n) x.val ∈ level T (n+1)) : x = 0 :=
  Subtype.ext (Submodule.disjoint_def.mp h.basis.disjoint _ hx x.prop)

include h in
theorem representative {y : V} (hy : y ∈ level T n) :
    ∃ x : P, y - (T^n) x.val ∈ level T (n+1) := by
  obtain ⟨hy,z,rfl⟩ := hy
  have hk : z ∈ Jordan.lower T n ⊔ P := by
    rw [h.basis.cover,mem_ker,pow_succ',mul_apply_eq_comp]
    exact hy
  obtain ⟨u,hu,x,hx,rfl⟩ := Submodule.mem_sup.mp hk
  refine ⟨⟨x,hx⟩,?_⟩
  change (T^n) (u+x) - (T^n) x ∈ _
  rw [map_add,add_sub_cancel_right]
  exact hu

end Homogeneous

end Signed

end BMSZ.Moment
