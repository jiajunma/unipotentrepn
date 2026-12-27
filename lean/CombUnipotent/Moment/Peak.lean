import CombUnipotent.Moment.EigenForm

/-! # The phase of the highest vector and the sign of its normalized grade -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Strings
open ClassicalSpace SYD Complex StringSpace
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

theorem high_phase (n : ℕ) :
    I^n * (-1 : ℂ)^(n/2) = phase ((-1 : ℂ)^n) := by
  have he : I^n = I^(n%2) * (-1 : ℂ)^(n/2) := by
    conv_lhs => rw [← Nat.mod_add_div n 2,pow_add,pow_mul,Complex.I_sq]
  have hs : (-1 : ℂ)^n = (-1 : ℂ)^(n%2) := by
    conv_lhs => rw [← Nat.mod_add_div n 2,pow_add,pow_mul]
    simp
  rw [he,mul_assoc,signs,mul_one,hs]
  have hm : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases hm with h|h <;> norm_num [h,phase]

/-- The tensor product of two phases i has phase -1. -/
def orientation (d : ℂ) (n : ℕ) : ℂ :=
  if d = -1 ∧ (-1 : ℂ)^n = -1 then -1 else 1

theorem orientation_spec (n : ℕ) :
    (phase (C.d * (-1)^n))⁻¹ * (I^n * (-1 : ℂ)^(n/2)) * phase C.d =
      orientation C.d n := by
  rw [high_phase]
  rcases C.d_cases with h|h <;>
    rcases mul_self_eq_one_iff.mp (StringSpace.signs n) with e|e <;>
      norm_num [h,e,orientation,phase,Complex.I_mul_I]

theorem on_first (n : ℕ) (x : V) :
    (model C n).S (slot (0 : Fin (n+1)) x) =
      slot 0 (orientation C.d n • C.S x) := by
  ext j
  change (phase (C.d * (-1)^n))⁻¹ • (eigen C n (slot 0 x) j) = _
  rw [eigen_apply]
  by_cases h : j = 0
  · subst j
    simp only [slot,LinearMap.single_apply,Pi.single_eq_same,weight,Fin.val_zero,pow_zero,
      mul_one,C.L_eq_phase_S,smul_smul]
    simp only [← orientation_spec C n,mul_assoc]
  · simp [slot,h]

theorem grade_choice [FiniteDimensional ℂ V] (n : ℕ) {a : ℂ} (ha : a*a = 1) :
    ∃ b : ℂ, orientation C.d n * b = a ∧
      finrank ℂ (eigenspace C.S a) = finrank ℂ (eigenspace C.S b) := by
  unfold orientation
  split
  · rename_i h
    refine ⟨-a,by simp,?_⟩
    have hb := C.gradingSignature_eq_of_d_neg h.1
    rcases mul_self_eq_one_iff.mp ha with e|e
    · subst a
      exact hb
    · subst a
      rw [neg_neg]
      exact hb.symm
  · exact ⟨a,one_mul _,rfl⟩

end Strings

end BMSZ.Moment
