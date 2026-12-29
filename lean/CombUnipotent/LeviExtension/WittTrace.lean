import CombUnipotent.LeviExtension.WittGrading
import Mathlib.LinearAlgebra.Trace

/-! # Equations of the actual split grading -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

theorem grading_cubic : grading hE ^ 3 = grading hE := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := hE.coordinates.surjective x
  simp only [pow_succ,pow_zero,one_mul,mul_apply_eq_comp,grading_blocks,neg_neg]

theorem grading_square : grading hE ^ 2 =
    hE.coordinates.conj ((1 : End ℂ E).prodMap
      ((0 : End ℂ (middle Q E)).prodMap (1 : End ℂ (opposite Q E)))) := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := hE.coordinates.surjective x
  rw [sq,mul_apply_eq_comp,grading_blocks,grading_blocks,neg_neg,
    LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem grading_trace : LinearMap.trace ℂ V (grading hE ^ 2) = 2 * (finrank ℂ E : ℂ) := by
  rw [grading_square,LinearMap.trace_conj',LinearMap.trace_prodMap',LinearMap.trace_prodMap',
    LinearMap.trace_one,LinearMap.trace_one,map_zero,zero_add,opposite_dim,two_mul]

end BMSZ.Theory.LeviExtension.CompactBase
