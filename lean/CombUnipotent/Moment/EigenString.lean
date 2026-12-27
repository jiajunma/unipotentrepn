import CombUnipotent.Orbit.SignedExistence

/-! # Cartan eigenbasis in each standard string of Section 9.1 -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Strings
open ClassicalSpace SYD Complex StringSpace
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

/-- In the eigenbasis of the rotation with eigenvalues i and -i, the
eigenvalue of L in slot j of degree n is i^n times the alternating weight. -/
def eigen (n : ℕ) : Module.End ℂ (Fin (n+1) → V) where
  toFun x j := (I^n * weight j) • C.L (x j)
  map_add' _ _ := funext fun _ ↦ by simp [smul_add]
  map_smul' c _ := funext fun _ ↦ by simp [smul_comm c]

/-- Antilinear structure on the same coordinates. -/
def conjugation (n : ℕ) : (Fin (n+1) → V) →ₗ⋆[ℂ] (Fin (n+1) → V) where
  toFun x j := (-I)^n • C.J (x j.rev)
  map_add' _ _ := funext fun _ ↦ by simp [smul_add]
  map_smul' c _ := funext fun _ ↦ by simp [map_smulₛₗ,smul_comm (conj c)]

variable {n : ℕ}

theorem eigen_apply (x : Fin (n+1) → V) (j : Fin (n+1)) :
    eigen C n x j = (I^n * weight j) • C.L (x j) := rfl

theorem conjugation_apply (x : Fin (n+1) → V) (j : Fin (n+1)) :
    conjugation C n x j = (-I)^n • C.J (x j.rev) := rfl

theorem phase_prod (n : ℕ) : I^n * (-I)^n = 1 := by
  rw [← mul_pow,mul_neg,I_mul_I,neg_neg,one_pow]

theorem phase_square (n : ℕ) : I^n * I^n = (-1 : ℂ)^n := by
  rw [← mul_pow,I_mul_I]

theorem conjugation_square (n : ℕ) : (-I)^n * (-I)^n = (-1 : ℂ)^n := by
  rw [← mul_pow,neg_mul_neg,I_mul_I]

theorem eigen_square (x : Fin (n+1) → V) :
    eigen C n (eigen C n x) = (C.d * (-1)^n) • x := by
  ext i
  rw [eigen_apply,eigen_apply,map_smul,C.L_sq,smul_smul,mul_mul_mul_comm,
    phase_square,StringSpace.sq,mul_one,smul_smul,mul_comm,Pi.smul_apply]

theorem real_square (x : Fin (n+1) → V) :
    conjugation C n (conjugation C n x) = (C.ε * C.d) • x := by
  ext i
  rw [conjugation_apply,conjugation_apply,Fin.rev_rev,map_smulₛₗ,C.J_sq,
    smul_smul,Pi.smul_apply]
  simp [mul_comm ((-I)^n),phase_prod]

theorem commutes (x : Fin (n+1) → V) :
    conjugation C n (eigen C n x) = eigen C n (conjugation C n x) := by
  ext i
  rw [conjugation_apply,eigen_apply,eigen_apply,conjugation_apply,map_smulₛₗ,map_smul,
    C.comm,smul_smul,smul_smul,map_mul,map_pow,Complex.conj_I]
  have hw : conj (weight i.rev) = weight i.rev := by simp [weight]
  rw [hw,← mul_assoc,conjugation_square,StringSpace.reverse,← mul_assoc,
    StringSpace.signs,one_mul,mul_right_comm,phase_prod,one_mul]

end Strings

end BMSZ.Moment
