import CombUnipotent.Cayley.Exponential

/-! # The change from the imaginary raising operator to the odd nilpotent in (9.2) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local instance ratEnd : Algebra ℚ (Module.End ℂ V) := Algebra.restrictScalars ℚ ℂ _

def exponential (a : Module.End ℂ V) := IsNilpotent.exp a

theorem exp_inverse {a : Module.End ℂ V} (ha : IsNilpotent a) :
    exponential (-a) * exponential a = 1 := ha.exp_neg_mul_exp_self

def change (F : Module.End ℂ V) (hF : IsNilpotent F) : V ≃ₗ[ℂ] V where
  toLinearMap := exponential (I • F)
  invFun := exponential (-(I • F))
  left_inv x := LinearMap.congr_fun (exp_inverse (hF.smul I)) x
  right_inv x := LinearMap.congr_fun (hF.smul I).exp_mul_exp_neg_self x

/-- The images of the two elements in (9.2). -/
def odd (H E F : Module.End ℂ V) := H + I • E + I • F

def imaginary (E : Module.End ℂ V) := I • E

variable {H E F : Module.End ℂ V}

theorem ad_step (hef : E * F - F * E = H) :
    bracket (I • F) (imaginary E) = H := by
  rw [bracket_apply,imaginary,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    mul_smul_comm,smul_smul,smul_smul,I_mul_I,neg_one_smul,neg_one_smul,neg_sub_neg,hef]

theorem ad_step_two (hhf : H * F - F * H = -(2 : ℂ) • F) :
    bracket (I • F) H = (2 : ℂ) • I • F := by
  rw [bracket_apply,smul_mul_assoc,mul_smul_comm,← smul_sub,
    ← neg_sub (H*F) (F*H),hhf,neg_smul,neg_neg,smul_comm]

theorem ad_stop (F : Module.End ℂ V) :
    bracket (I • F) ((2 : ℂ) • I • F) = 0 := by
  rw [bracket_apply,mul_smul_comm,smul_mul_assoc (2:ℂ),sub_self]

theorem ad_exp (hef : E * F - F * E = H) (hhf : H * F - F * H = -(2 : ℂ) • F)
    (hF : IsNilpotent F) : IsNilpotent.exp (bracket (I • F)) (imaginary E) = odd H E F := by
  let B := bracket (I • F)
  have h₂ : (B^2) (imaginary E) = (2 : ℂ) • I • F := by
    rw [pow_two,mul_apply_eq_comp,ad_step hef,ad_step_two hhf]
  have h₃ : (B^3) • imaginary E = 0 := by
    rw [Module.End.smul_def,pow_succ',mul_apply_eq_comp,h₂,ad_stop]
  change IsNilpotent.exp B • imaginary E = _
  rw [IsNilpotent.exp_smul_eq_sum h₃ (nilpotent_bracket (hF.smul I))]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Module.End.smul_def,pow_zero,
    pow_one,one_apply_eq_self,h₂]
  rw [ad_step hef]
  have hs (q : ℚ) (u : Module.End ℂ V) : q • u = (q:ℂ) • u := rfl
  simp only [hs]
  norm_num [Nat.factorial,odd,imaginary]
  module

theorem intertwine (hef : E * F - F * E = H) (hhf : H * F - F * H = -(2 : ℂ) • F)
    (hF : IsNilpotent F) (x : V) :
    odd H E F (change F hF x) = change F hF (imaginary E x) := by
  have h := ad_exp hef hhf hF
  rw [conjugation (hF.smul I)] at h
  rw [← h,mul_apply_eq_comp]
  change (exponential (I • F) * imaginary E) (exponential (-(I • F)) (exponential (I • F) x)) = _
  rw [← mul_apply_eq_comp (exponential (-(I • F))),exp_inverse (hF.smul I)]
  rfl

end BMSZ.Cayley
