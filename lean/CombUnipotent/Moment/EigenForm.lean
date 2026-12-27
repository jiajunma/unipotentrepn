import CombUnipotent.Moment.EigenString

/-! # All classical-space identities in the Cartan eigenbasis -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Strings
open ClassicalSpace SYD Complex StringSpace
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable {n : ℕ}

theorem form_real (x y : Fin (n+1) → V) :
    pairing C n (conjugation C n x) (conjugation C n y) = conj (pairing C n x y) := by
  rw [pairing_apply,pairing_apply,← sum_rev (fun i ↦ weight i * C.B (x i) (y i.rev)),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjugation_apply,conjugation_apply,Fin.rev_rev,LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right,C.B_J,map_mul,← mul_assoc ((-I)^n),
    conjugation_square,← mul_assoc]
  have hw : conj (weight i.rev) = weight i.rev := by simp [weight]
  rw [hw,StringSpace.reverse,mul_comm (weight i)]

theorem form_eigen (x y : Fin (n+1) → V) :
    pairing C n (eigen C n x) (eigen C n y) = pairing C n x y := by
  rw [pairing_apply,pairing_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [eigen_apply,eigen_apply,LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,
    C.B_L,← mul_assoc (I^n * _),mul_mul_mul_comm (I^n) (weight i) _ (weight i.rev),
    phase_square,StringSpace.prod,StringSpace.signs,one_mul]

theorem positive (x : Fin (n+1) → V) (hx : x ≠ 0) :
    0 < (pairing C n (eigen C n x) (conjugation C n x)).re := by
  have he : pairing C n (eigen C n x) (conjugation C n x) =
      ∑ i, C.B (C.L (x i)) (C.J (x i)) := by
    rw [pairing_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [eigen_apply,conjugation_apply,Fin.rev_rev,
      LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,← mul_assoc,
      mul_left_comm (weight i),StringSpace.sq,mul_one,← mul_assoc,phase_prod,one_mul]
  rw [he]
  exact positive_sum (fun _ ↦ C) x hx

def model (n : ℕ) : ClassicalSpace (Fin (n+1) → V) where
  ε := C.ε * (-1)^n
  d := C.d * (-1)^n
  ε_sq := (StringSpace.space C n).ε_sq
  d_sq := (StringSpace.space C n).d_sq
  B := pairing C n
  J := conjugation C n
  L := eigen C n
  B_swap := (StringSpace.space C n).B_swap
  J_sq x := by rw [real_square,mul_mul_mul_comm,StringSpace.signs,mul_one]
  L_sq := eigen_square C
  B_J := form_real C
  B_L := form_eigen C
  comm := commutes C
  pos := positive C

theorem shift_odd (n : ℕ) : shift n ∈ (model C n).p := by
  refine ⟨StringSpace.skew C n,fun x ↦ ?_⟩
  change (phase (C.d * (-1)^n))⁻¹ • eigen C n (shift n x) =
    -shift n ((phase (C.d * (-1)^n))⁻¹ • eigen C n x)
  rw [map_smul,← smul_neg]
  congr 1
  ext i
  cases i using Fin.lastCases <;> simp [eigen_apply,step]

end Strings

end BMSZ.Moment
