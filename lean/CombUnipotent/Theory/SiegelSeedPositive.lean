import CombUnipotent.Theory.SiegelSeedCharacter

/-! # The positive grade as the compact action on the isotropic plane -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

namespace Frame
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} (D : Frame C)
open Real (exp)

def plus : D.X →ₗ[ℂ] Fock.P C where
  toFun x := ⟨_,SiegelLift.grade_vector D.hd x.val⟩
  map_add' x y := Subtype.ext (by
    change (x.val + y.val) + (-Complex.I) • C.L (x.val + y.val) =
      (x.val + (-Complex.I) • C.L x.val) + (y.val + (-Complex.I) • C.L y.val)
    rw [map_add,smul_add,add_add_add_comm])
  map_smul' a x := Subtype.ext (by
    change a • x.val + (-Complex.I) • C.L (a • x.val) =
      a • (x.val + (-Complex.I) • C.L x.val)
    rw [map_smul,smul_add,smul_comm a])

theorem plus_apply (x : D.X) : (D.plus x).val = x.val + (-Complex.I) • C.L x.val := rfl

theorem plus_proj (x : D.X) : D.proj (D.plus x) = x := by
  rw [D.plus_apply,map_add,D.proj_X x.prop,map_smul,D.proj_Y (D.LX x.prop),
    smul_zero,add_zero]

theorem proj_L (v : V) : D.proj (C.L v) = C.L (v - D.proj v) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := D.decompose v
  rw [map_add,map_add,D.proj_Y (D.LX hx),D.proj_X (D.LY hy),zero_add,map_add,
    D.proj_X hx,D.proj_Y hy,add_zero,add_sub_cancel_left]

theorem proj_plus (v : Fock.P C) :
    D.plus (⟨D.proj v,D.proj_mem v⟩ : D.X) = v := by
  have hv : C.L v = Complex.I • v.val := by
    rw [C.L_eq_phase_S,Fock.mem_P.mp v.prop]
    norm_num [ClassicalSpace.phase,D.hd]
  have he := D.proj_L v.val
  rw [hv,map_smul] at he
  have h := congrArg C.L he
  rw [map_smul,C.L_sq,D.hd,neg_one_smul] at h
  apply Subtype.ext
  rw [D.plus_apply]
  change D.proj v + (-Complex.I) • C.L (D.proj v) = v.val
  rw [neg_smul,h,neg_neg,add_sub_cancel]

def grade : D.X ≃ₗ[ℂ] Fock.P C :=
  LinearEquiv.ofBijective D.plus
    ⟨fun x y e ↦ Subtype.ext ((D.plus_proj x).symm.trans
      ((congrArg (fun v : Fock.P C ↦ D.proj v) e).trans (D.plus_proj y))),
      fun v ↦ ⟨_,D.proj_plus v⟩⟩

end Frame

end BMSZ.Theory.SiegelSeed
