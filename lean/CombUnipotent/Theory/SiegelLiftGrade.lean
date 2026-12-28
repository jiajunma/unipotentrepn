import CombUnipotent.Theory.SiegelLiftReflection

/-! # The rank-one determinant on the positive grade -/

noncomputable section

namespace BMSZ.Theory.SiegelLift
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open BMSZ.Theory.SiegelCharacter Analysis.Symplectic
open Analysis.Symplectic.Two Analysis.Symplectic.Two.Inactive ClassicalSpace
open Analysis.Polar.Conjugacy

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {x : V}

theorem grade_vector (hd : C.d = -1) (x : V) : x + (-Complex.I) • C.L x ∈ Fock.P C := by
  rw [Fock.positive_grade hd,Module.End.mem_eigenspace_iff,map_add,map_smul,C.L_sq,
    hd,smul_add,smul_smul,smul_smul]
  simp [Complex.I_mul_I,add_comm]

theorem grade_inner (hd : C.d = -1) (v : Fock.P C) (x : V) :
    C.h v (C.L x) = -Complex.I * C.h v x := by
  have h : C.L v = Complex.I • v.val := by
    rw [C.L_eq_phase_S,Fock.mem_P.mp v.prop]
    norm_num [ClassicalSpace.phase,hd]
  have hu := hL C v x
  rw [h,hsmul] at hu
  rw [← hu,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

theorem grade_reflect (hd : C.d = -1) (hp : C.h x (C.L x) = 0) (v : Fock.P C) :
    reflect C x v = v.val + ((-1-1) * C.h v x) • (x + (-Complex.I) • C.L x) := by
  have hv : C.h (C.L x) x = 0 := by rw [← C.h_conj,hp,map_zero]
  simp only [reflect,LinearMap.comp_apply,phaseLine_apply,hadd,hsmul,hv,mul_zero,add_zero,
    grade_inner hd,smul_add,smul_smul]
  rw [add_right_comm,add_assoc]
  congr 3
  ring

theorem grade_minus [FiniteDimensional ℂ V] (hd : C.d = -1)
    (hx : C.h x x = 1) (hp : C.h x (C.L x) = 0)
    (a : C.realGroup) (ha : a.val ∈ C.compactGroup) (he : ∀ v, a.val v = reflect C x v) :
    LinearMap.det (OrthogonalSum.positive C a) = -1 := by
  let y : Fock.P C := ⟨_,grade_vector hd x⟩
  let f : Fock.P C →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ (-1-1) * C.h v x
      map_add' := fun v w ↦ by simp only [Submodule.coe_add,hadd,mul_add]
      map_smul' := fun z v ↦ by simp only [Submodule.coe_smul_of_tower,hsmul,
        RingHom.id_apply,smul_eq_mul,mul_left_comm] }
  have h : Fock.posK a ha = 1 + f.smulRight y := by
    exact LinearMap.ext (fun v ↦ Subtype.ext ((he _).trans (grade_reflect hd hp v)))
  rw [← Fock.posK_det a ha,h,ClassicalSpace.det_line]
  change 1 + (-1-1) * C.h (x + (-Complex.I) • C.L x) x = -1
  have hv : C.h (C.L x) x = 0 := by rw [← C.h_conj,hp,map_zero]
  rw [hadd,hsmul,hv,hx]
  ring

end BMSZ.Theory.SiegelLift
