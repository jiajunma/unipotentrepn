import CombUnipotent.Theory.SiegelDeterminantVacuum

/-! # A nonzero real vector in the positive-grade kernel -/

noncomputable section

namespace BMSZ.Theory.SiegelDeterminant
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open ClassicalSpace Analysis.Symplectic.Two.Inactive Analysis.Polar.Conjugacy
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} (he : C.ε = 1) (hd : C.d = 1)
  (h : finrank ℂ W < finrank ℂ (Fock.P C)) {f : V →ₗ[ℂ] W} (hf : C.homJ D f = f)

omit [FiniteDimensional ℂ V] in
include h hd in
theorem positive_kernel (f : V →ₗ[ℂ] W) :
    ∃ x : V, x ≠ 0 ∧ f x = 0 ∧ C.L x = x := by
  let j := f.comp (Fock.P C).subtype
  have hi : ¬ Function.Injective j :=
    fun e ↦ (not_le.mpr h) (LinearMap.finrank_le_finrank_of_injective e)
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.ker_eq_bot.mp hi)
  refine ⟨x.val,fun e ↦ hx' (Subtype.ext e),hx,?_⟩
  rw [C.L_eq_phase_S,Fock.mem_P.mp x.prop]
  simp [ClassicalSpace.phase,hd]

include he hd h hf

omit [FiniteDimensional ℂ V] in
theorem real_kernel : ∃ x : V, x ≠ 0 ∧ f x = 0 ∧ C.L x = x ∧ C.J x = x := by
  obtain ⟨x,hx,hf',hl⟩ := positive_kernel hd h f
  have hz : f (C.J x) = 0 := by
    rw [← hf,C.homJ_apply_J,hf',map_zero]
  have hk : C.L (C.J x) = C.J x := by rw [← C.comm,hl]
  by_cases ha : C.J x + x = 0
  · refine ⟨Complex.I • x,smul_ne_zero Complex.I_ne_zero hx,?_,?_,?_⟩
    · rw [map_smul,hf',smul_zero]
    · rw [map_smul,hl]
    rw [map_smulₛₗ,Complex.conj_I,eq_neg_of_add_eq_zero_left ha,neg_smul,smul_neg,neg_neg]
  refine ⟨C.J x + x,ha,?_,?_,?_⟩
  · rw [map_add,hz,hf',add_zero]
  · rw [map_add,hk,hl]
  rw [map_add,C.J_sq,he,hd,one_mul,one_smul,add_comm]

omit [FiniteDimensional ℂ V] in
theorem unit_kernel : ∃ x : V, RealUnit C 1 x ∧ f x = 0 := by
  obtain ⟨x,hx,hf',hl,hj⟩ := real_kernel he hd h hf
  obtain ⟨z,hz,hu⟩ := scale_unit C hx
  refine ⟨z • x,⟨?_,?_,hu⟩,?_⟩
  · rw [map_smulₛₗ,hz,hj]
  · rw [map_smul,hl,one_smul]
  rw [map_smul,hf',smul_zero]

end BMSZ.Theory.SiegelDeterminant
