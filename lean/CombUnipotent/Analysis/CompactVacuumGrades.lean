import CombUnipotent.Analysis.CompactVacuumCanonical

/-! # The determinant on a grade and the eigenspace in (4.6) -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}


namespace Fock
open LinearMap Module.End

abbrev P (C : ClassicalSpace V) := eigenspace C.S 1
abbrev N (C : ClassicalSpace V) := eigenspace C.S (-1)

theorem mem_P {x : V} : x ∈ P C ↔ C.S x = x := by
  simp [P]

theorem mem_N {x : V} : x ∈ N C ↔ C.S x = -x := by
  simp [N]

theorem positive_grade (h : C.d = -1) : P C = eigenspace C.L Complex.I := by
  ext x
  rw [mem_P,mem_eigenspace_iff,C.L_eq_phase_S,ClassicalSpace.phase,h,
    ite_eq_right (by norm_num : (-1 : ℂ) ≠ 1)]
  constructor
  · rintro h; rw [h]
  intro e
  have he := congrArg (fun v ↦ Complex.I⁻¹ • v) e
  simpa only [inv_smul_smul₀ Complex.I_ne_zero] using he

variable (a : C.realGroup)

abbrev posK (ha : a.val ∈ C.compactGroup) := grade C a ha

def negK (ha : a.val ∈ C.compactGroup) : Module.End ℂ (N C) :=
  a.val.toLinearMap.restrict (p := N C) fun x hx ↦ mem_N.mpr
    ((S_comm C a ha x).trans (by rw [mem_N.mp hx,map_neg];rfl))

theorem negative_P {x : V} (hx : x ∈ P C) : negative C a x = x := by
  rw [OrthogonalSum.neg_apply,plus_fixed C (mem_P.mp hx),minus_kills C (mem_P.mp hx),map_zero,add_zero]

theorem negative_N {x : V} (hx : x ∈ N C) : negative C a x = a.val x := by
  rw [OrthogonalSum.neg_apply,minus_fixed C (mem_N.mp hx),plus_kills C (mem_N.mp hx),zero_add]

variable [FiniteDimensional ℂ V]
theorem posK_det (ha : a.val ∈ C.compactGroup) : LinearMap.det (posK a ha) = LinearMap.det (positive C a) :=
  (det_grade C a ha).symm

theorem negK_det (ha : a.val ∈ C.compactGroup) : LinearMap.det (negK a ha) = LinearMap.det (negative C a) := by
  have hp : P C ∈ invtSubmodule (negative C a) := fun x hx ↦ by rwa [Submodule.mem_comap,negative_P a hx]
  have hn : N C ∈ invtSubmodule (negative C a) :=
    fun x hx ↦ by rw [Submodule.mem_comap,negative_N a hx]; exact (negK a ha ⟨x,hx⟩).property
  have he : (negative C a).restrict (p:=P C) (q:=P C) hp = 1 :=
    LinearMap.ext fun x ↦ Subtype.ext (negative_P a x.property)
  have he' : (negative C a).restrict (p:=N C) (q:=N C) hn = negK a ha :=
    LinearMap.ext fun x ↦ Subtype.ext (negative_N a x.property)
  rw [det_eq_det_restrict_mul_of_isCompl C.grading_isCompl hp hn,he,he',map_one,one_mul]

end Fock
end BMSZ.Analysis.Symplectic.Two
