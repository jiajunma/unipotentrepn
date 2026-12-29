import CombUnipotent.Annihilator.KillingKernel

/-! # Extending linear forms on the centre by a trace correction -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.LieData
open Module LieAlgebra LieModule
open scoped Classical

variable (D : LieData)

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {f : Dual ℂ D.L} {b : Module.End ℂ D.L}

theorem central_error (h : D.Reductive) (hb : ∀ x y, killingForm ℂ D.L (b x) y = f ⁅x,y⁆)
    (x y : D.L) : ad ℂ D.L y * ⁅b,ad ℂ D.L x⁆ = ad ℂ D.L y * ad ℂ D.L (b x) := by
  rw [← sub_eq_zero,← mul_sub]
  apply LinearMap.ext
  intro z
  change ⁅y,b ⁅x,z⁆ - ⁅x,b z⁆ - ⁅b x,z⁆⁆ = 0
  apply (mem_maxTrivSubmodule ℂ D.L D.L _).mp _ y
  apply D.central_of_radical h
  apply LinearMap.ext
  intro w
  rw [map_sub,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,hb,
    traceForm_apply_lie_apply' ℂ D.L D.L x,traceForm_apply_lie_apply ℂ D.L D.L (b x),
    hb,hb,leibniz_lie x z w,map_add,sub_neg_eq_add,sub_self,LinearMap.zero_apply]

theorem on_commutators (h : D.Reductive) (hb : ∀ x y, killingForm ℂ D.L (b x) y = f ⁅x,y⁆)
    (x y : D.L) : LinearMap.trace ℂ D.L (b * ad ℂ D.L ⁅x,y⁆) = f ⁅x,y⁆ := by
  rw [LieHom.map_lie,← LinearMap.trace_lie_mul_eq,LinearMap.trace_mul_comm,
    D.central_error h hb x y,LinearMap.trace_mul_comm,← hb x y,killingForm_apply_apply,
    Module.End.mul_eq_comp]

/-- This is a Lie algebra character. On central elements it has the
original values, and the subtracted term kills the centre. -/
theorem extends_centre (h : D.Reductive) (f : Dual ℂ D.L) :
    ∃ χ : Dual ℂ D.L, (∀ x y : D.L, χ ⁅x,y⁆ = 0) ∧
      ∀ z ∈ center ℂ D.L, χ z = f z := by
  obtain ⟨b,hb⟩ := D.represents h f
  let t : Dual ℂ D.L := {
    toFun := fun x ↦ LinearMap.trace ℂ D.L (b * ad ℂ D.L x)
    map_add' := by intro x y; rw [map_add,mul_add,map_add]
    map_smul' := by intro c x; rw [map_smul,mul_smul_comm,map_smul,RingHom.id_apply] }
  refine ⟨f-t,fun x y ↦ sub_eq_zero.mpr (D.on_commutators h hb x y).symm,fun z hz ↦ ?_⟩
  change f z - LinearMap.trace ℂ D.L (b * ad ℂ D.L z) = f z
  rw [D.central_ad z hz,mul_zero,map_zero,sub_zero]

end BMSZ.Counting.Continuation.AV.LieData
