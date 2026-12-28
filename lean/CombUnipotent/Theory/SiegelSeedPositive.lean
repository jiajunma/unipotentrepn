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
  toFun x := ⟨x.val + C.S x.val,Fock.mem_P.mpr
    (by rw [map_add,C.S_sq,add_comm])⟩
  map_add' x y := Subtype.ext (by
    change (x.val + y.val) + C.S (x.val + y.val) =
      (x.val + C.S x.val) + (y.val + C.S y.val)
    rw [map_add,add_add_add_comm])
  map_smul' a x := Subtype.ext (by
    change a • x.val + C.S (a • x.val) = a • (x.val + C.S x.val)
    rw [map_smul,smul_add])

theorem plus_apply (x : D.X) : (D.plus x).val = x.val + C.S x.val := rfl

theorem plus_proj (x : D.X) : D.proj (D.plus x) = x := by
  rw [D.plus_apply,map_add,D.proj_X x.prop,C.S_apply,map_smul,D.proj_Y (D.LX x.prop),
    smul_zero,add_zero]

theorem proj_L (v : V) : D.proj (C.L v) = C.L (v - D.proj v) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := D.decompose v
  rw [map_add,map_add,D.proj_Y (D.LX hx),D.proj_X (D.LY hy),zero_add,map_add,
    D.proj_X hx,D.proj_Y hy,add_zero,add_sub_cancel_left]

theorem proj_plus (v : Fock.P C) :
    D.plus (⟨D.proj v,D.proj_mem v⟩ : D.X) = v := by
  have he : D.proj v = C.S (v.val - D.proj v) := by
    calc
      _ = D.proj (C.S v.val) := by rw [Fock.mem_P.mp v.prop]
      _ = _ := by rw [C.S_apply,map_smul,D.proj_L,C.S_apply]
  have h := congrArg C.S he
  rw [C.S_sq] at h
  apply Subtype.ext
  change D.proj v + C.S (D.proj v) = v.val
  rw [h,add_sub_cancel]

def grade : D.X ≃ₗ[ℂ] Fock.P C :=
  LinearEquiv.ofBijective D.plus
    ⟨fun x y e ↦ Subtype.ext ((D.plus_proj x).symm.trans
      ((congrArg (fun v : Fock.P C ↦ D.proj v) e).trans (D.plus_proj y))),
      fun v ↦ ⟨_,D.proj_plus v⟩⟩

end Frame

end BMSZ.Theory.SiegelSeed
