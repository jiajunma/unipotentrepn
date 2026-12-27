import CombUnipotent.Cartans.RealMatrixSpModel

/-! # Grading signatures of the standard Cartan matrices -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

namespace Data
variable [Fintype I] (D : Data I)

theorem signature_eq (p q : ℕ) (hs : Fintype.card I = p+q)
    (hd : (D.space.gradingSignature.1 : ℂ) - D.space.gradingSignature.2 = (p : ℂ)-q) :
    D.space.gradingSignature = (p,q) := by
  have ht := D.space.gradingSignature_sum
  rw [show finrank ℂ (Vec I) = Fintype.card I from Module.finrank_pi _,hs] at ht
  have hr : D.space.gradingSignature.1 + q = p + D.space.gradingSignature.2 := by
    apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_add,Nat.cast_add]
    exact sub_eq_sub_iff_add_eq_add.mp hd
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem balanced (h : D.d = -1) (n : ℕ) (hn : Fintype.card I = n+n) :
    D.space.gradingSignature = (n,n) := by
  apply D.signature_eq _ _ hn
  rw [D.space.gradingSignature_eq_of_d_neg h,sub_self,sub_self]

theorem difference [DecidableEq I] (hd : D.d = 1) :
    (D.space.gradingSignature.1 : ℂ) - D.space.gradingSignature.2 =
      ∑ i, if D.pair (D.bar i) = i then D.ε*D.d*D.j (D.pair i)*D.k i else 0 := by
  have he : D.space.S = D.L := by
    change (ClassicalSpace.phase D.d)⁻¹ • D.L = _
    rw [hd,ClassicalSpace.phase,ite_eq_left rfl,inv_one,one_smul]
  rw [← grading_trace,he,LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I)]
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  change D.L (letter i) i = _
  rw [D.L_letter,Pi.smul_apply,letter_apply,smul_eq_mul]
  simp [eq_comm]

end Data

namespace Signs
variable (t s r : ℕ)

theorem sp_signature (A : Type) [Fintype A] :
    (realSympl t s A).space.gradingSignature = (2*t+s+Fintype.card A,2*t+s+Fintype.card A) := by
  refine Data.balanced _ rfl _ ?_
  rw [paired_card]
  omega

theorem qso_signature :
    (quatOrth t s).space.gradingSignature = (2*t+s,2*t+s) := by
  refine Data.balanced _ rfl _ ?_
  rw [paired_card,Fintype.card_fin]
  omega

theorem qsp_trace :
    ((quatSympl t s r).space.gradingSignature.1 : ℂ) -
      (quatSympl t s r).space.gradingSignature.2 = 2*r-2*s := by
  rw [Data.difference _ rfl,Fintype.sum_prod_type]
  norm_num [quatSympl,model,qsp,Doubled,Fintype.sum_sum_type,Fintype.sum_prod_type,k,j,phase,bar,onLines_apply,
    realAction,complexPair,compact]
  ring

theorem qsp_signature :
    (quatSympl t s r).space.gradingSignature = (2*t+2*r,2*t+2*s) := by
  apply Data.signature_eq
  · rw [paired_card,Fintype.card_fin,add_zero]
  · rw [qsp_trace]
    push_cast
    ring

end Signs

end BMSZ.Counting.RealMatrix.Standard
