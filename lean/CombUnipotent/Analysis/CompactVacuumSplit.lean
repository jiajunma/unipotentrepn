import CombUnipotent.Analysis.CompactVacuumHom

/-! # The annihilation polarization as a pair of Hom spaces -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}


namespace Fock
open LinearMap Module

abbrev Bi (C : ClassicalSpace V) (D : ClassicalSpace W) :=
  (P C →ₗ[ℂ] N D) × (N C →ₗ[ℂ] P D)

def projP (C : ClassicalSpace V) : V →ₗ[ℂ] P C :=
  (plus C).codRestrict (P C) (fun x ↦ mem_P.mpr (S_plus C x))

def projN (C : ClassicalSpace V) : V →ₗ[ℂ] N C :=
  (minus C).codRestrict (N C) (fun x ↦ mem_N.mpr (S_minus C x))

theorem projP_S (C : ClassicalSpace V) (x : V) : projP C (C.S x) = projP C x := by
  apply Subtype.ext
  change plus C (C.S x) = plus C x
  rw [plus_apply,C.S_sq,add_comm,plus_apply]

theorem projN_S (C : ClassicalSpace V) (x : V) : projN C (C.S x) = -projN C x := by
  apply Subtype.ext
  change minus C (C.S x) = -minus C x
  rw [minus_apply,C.S_sq,minus_apply,← smul_neg,neg_sub]

def join (u : Bi C D) : V →ₗ[ℂ] W :=
  (N D).subtype.comp (u.1.comp (projP C)) + (P D).subtype.comp (u.2.comp (projN C))

theorem join_apply (u : Bi C D) (x) :
    join u x = (u.1 (projP C x)).val + (u.2 (projN C x)).val := rfl

variable (d : C.IsHoweDual D)

include d in
theorem join_mem (u : Bi C D) : join u ∈ C.polarization D := by
  apply (C.mem_polarization_iff D d _).mpr
  intro x
  rw [join_apply,map_add,mem_N.mp (u.1 _).property,mem_P.mp (u.2 _).property,join_apply,
    projP_S,projN_S,map_neg,Submodule.coe_neg,neg_add,neg_neg]

def first (d : C.IsHoweDual D) (f : C.polarization D) : P C →ₗ[ℂ] N D :=
  f.val.restrict fun x hx ↦ mem_N.mpr (by
    rw [(C.mem_polarization_iff D d _).mp f.property,mem_P.mp hx])

def second (d : C.IsHoweDual D) (f : C.polarization D) : N C →ₗ[ℂ] P D :=
  f.val.restrict fun x hx ↦ mem_P.mpr (by
    rw [(C.mem_polarization_iff D d _).mp f.property,mem_N.mp hx,map_neg,neg_neg])

def split (d : C.IsHoweDual D) : C.polarization D ≃ₗ[ℂ] Bi C D where
  toFun f := (first d f,second d f)
  invFun u := ⟨join u,join_mem d u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change f.val (plus C x) + f.val (minus C x) = f.val x
    rw [← map_add,plus_add_minus]
  right_inv u := by
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      apply Subtype.ext
      change join u x.val = (u.1 x).val
      have e : projP C x.val = x := Subtype.ext (plus_fixed C (mem_P.mp x.property))
      have h : projN C x.val = 0 := Subtype.ext (minus_kills C (mem_P.mp x.property))
      rw [join_apply,e,h,map_zero,Submodule.coe_zero,add_zero]
    · apply LinearMap.ext
      intro x
      apply Subtype.ext
      change join u x.val = (u.2 x).val
      have e : projN C x.val = x := Subtype.ext (minus_fixed C (mem_N.mp x.property))
      have h : projP C x.val = 0 := Subtype.ext (plus_kills C (mem_N.mp x.property))
      rw [join_apply,e,h,map_zero,Submodule.coe_zero,zero_add]

end Fock
end BMSZ.Analysis.Symplectic.Two
