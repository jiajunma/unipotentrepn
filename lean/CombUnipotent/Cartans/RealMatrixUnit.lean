import CombUnipotent.Cartans.RealMatrixSymmetry

/-! # Choice of normalized eigenvectors compatible with real conjugation -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {C : ClassicalSpace V}

omit [FiniteDimensional ℂ V] in
theorem normalize {v : V} (hv : v ≠ 0) (C : ClassicalSpace V) :
    ∃ c : ℝ, C.h ((c:ℂ) • v) ((c:ℂ) • v) = 1 := by
  have hp := C.h_pos hv
  have h := Complex.conj_eq_iff_re.mp (C.h_conj v v)
  let r := Real.sqrt (C.h v v).re
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hs : r * r = (C.h v v).re := Real.mul_self_sqrt hp.le
  refine ⟨r⁻¹,?_⟩
  rw [ClassicalSpace.h,map_smul C.L,map_smulₛₗ C.J,LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right,Complex.conj_ofReal,← mul_assoc]
  change _ * C.h v v = _
  rw [← h,← Complex.ofReal_mul,← Complex.ofReal_mul]
  exact_mod_cast (show r⁻¹*r⁻¹*(C.h v v).re = 1 by rw [← hs,← mul_inv,inv_mul_cancel₀
    (mul_ne_zero hr hr)])

namespace Element
variable (R : Element C)

theorem fixed_vector (h : C.ε*C.d = 1) (i : R.Weight) (hi : i.val.im = 0) :
    ∃ x, R.op.HasEigenvector i.val x ∧ C.J x = x := by
  obtain ⟨x,hx⟩ := R.exists_vector i
  have he := HasEigenvector.apply_eq_smul hx
  have hj := R.J_weight he
  rw [Complex.conj_eq_iff_im.mpr hi] at hj
  by_cases hz : x + C.J x = 0
  · refine ⟨Complex.I • x,⟨mem_eigenspace_iff.mpr ?_,smul_ne_zero Complex.I_ne_zero hx.2⟩,?_⟩
    · rw [map_smul,he,smul_comm]
    · rw [map_smulₛₗ,Complex.conj_I,← neg_eq_iff_add_eq_zero.mpr hz,neg_smul_neg]
  · exact ⟨x + C.J x,⟨mem_eigenspace_iff.mpr (by rw [map_add,he,hj,smul_add]),hz⟩,
      by rw [map_add,C.J_sq,h,one_smul,add_comm]⟩

theorem unit_exists (h : C.ε*C.d = 1) (i : R.Weight) :
    ∃ x, R.op.HasEigenvector i.val x ∧ C.h x x = 1 ∧ (i.val.im = 0 → C.J x = x) := by
  have hx : ∃ x, R.op.HasEigenvector i.val x ∧ (i.val.im = 0 → C.J x = x) := by
    by_cases hi : i.val.im = 0
    · obtain ⟨x,hx,hj⟩ := R.fixed_vector h i hi
      exact ⟨x,hx,fun _ ↦ hj⟩
    · obtain ⟨x,hx⟩ := R.exists_vector i
      exact ⟨x,hx,fun he ↦ (hi he).elim⟩
  obtain ⟨x,hx,hj⟩ := hx
  obtain ⟨c,hc⟩ := normalize hx.2 C
  refine ⟨(c:ℂ) • x,⟨mem_eigenspace_iff.mpr ?_,?_⟩,hc,fun hi ↦ ?_⟩
  · rw [map_smul,HasEigenvector.apply_eq_smul hx,smul_comm]
  · intro hz
    simp [hz,ClassicalSpace.h] at hc
  · rw [map_smulₛₗ,Complex.conj_ofReal,hj hi]
end Element

end BMSZ.Counting.RealMatrix.Regular
