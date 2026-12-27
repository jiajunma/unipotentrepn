import CombUnipotent.Cartans.RealMatrixGrade

/-! # Classical spaces attached to the paired basis and the extra orthogonal axis -/

noncomputable section

namespace BMSZ.Counting.RealMatrix
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines

namespace FormData
variable {I : Type} (D : FormData I)

/-- Add a real line of sign + when positive is true and of sign − otherwise. -/
def adjoin (positive : Bool) : FormData (I ⊕ Unit) where
  partner := sumCongr D.partner (Equiv.refl _)
  real := sumCongr D.real (Equiv.refl _)
  partner_sq := by rintro (i|i) <;> simp [D.partner_sq]
  real_sq := by rintro (i|i) <;> simp [D.real_sq]
  commute := by rintro (i|i) <;> simp [D.commute]
  b := Sum.elim D.b (fun _ ↦ if positive then 1 else -1)
  j := Sum.elim D.j (fun _ ↦ 1)
  b_sq := by rintro (i|i); exact D.b_sq i; cases positive <;> simp
  j_sq := by rintro (i|i); exact D.j_sq i; exact one_mul _
  b_partner := by rintro (i|i); exact D.b_partner i; rfl
  j_partner := by rintro (i|i); exact D.j_partner i; rfl
  b_real := by rintro (i|i); exact D.b_real i; rfl
  j_real := by rintro (i|i); exact D.j_real i; rfl

variable [Fintype I]

theorem adjoin_trace (positive : Bool) :
    ((D.adjoin positive).space.gradingSignature.1 : ℂ) -
      (D.adjoin positive).space.gradingSignature.2 =
    ((D.space.gradingSignature.1 : ℂ) - D.space.gradingSignature.2) +
      if positive then 1 else -1 := by
  rw [signature_difference,signature_difference,Fintype.sum_sum_type]
  simp [adjoin,grade,sign]
  apply sum_congr rfl
  intro i _
  by_cases h : D.partner (D.real i) = i <;> simp [h]

end FormData

def paired (t s r : ℕ) (A : Type) : FormData (LinesOf t s r A) where
  partner := Paired.swap _
  real := bar t s r A
  partner_sq := by rintro ⟨i,b⟩; simp
  real_sq := bar_sq
  commute := onLines_paired _
  b _ := 1
  j := coeff
  b_sq _ := one_mul _
  j_sq i := by simp only [coeff]; split_ifs <;> simp
  b_partner _ := rfl
  j_partner _ := rfl
  b_real _ := rfl
  j_real := coeff_bar

abbrev odd (t s r : ℕ) (A : Type) (positive : Bool) := (paired t s r A).adjoin positive

variable {t s r : ℕ} {A : Type}

theorem paired_fixed (i : LinesOf t s r A) :
    (paired t s r A).grade i = i ↔ compactAxis i.1 = true := by
  rw [← compact_iff,FormData.grade_apply]
  change Paired.swap _ (bar t s r A i) = i ↔ _
  have he : Paired.swap _ (Paired.swap _ i) = i := by rcases i with ⟨j,b⟩; simp
  exact ⟨fun h ↦ (Paired.swap _).injective (h.trans he.symm),fun h ↦ (congrArg _ h).trans he⟩

variable (t s r : ℕ) (A : Type) [Fintype A]

theorem paired_trace :
    (((paired t s r A).space.gradingSignature.1 : ℂ) -
      (paired t s r A).space.gradingSignature.2) = 2 * r - 2 * s := by
  rw [FormData.signature_difference,Fintype.sum_prod_type]
  simp [paired_fixed,FormData.sign,Fintype.sum_sum_type,
    show (paired t s r A).b = fun _ ↦ (1 : ℂ) from rfl,
    show (paired t s r A).j = coeff from rfl,
    compactAxis,coeff,positive]
  ring

theorem paired_card : Fintype.card (LinesOf t s r A) =
    (2*t + Fintype.card A + 2*r) + (2*t + Fintype.card A + 2*s) := by
  simp [LinesOf,Axes,Doubled]
  omega

theorem paired_signature : (paired t s r A).space.gradingSignature =
    (2*t + Fintype.card A + 2*r, 2*t + Fintype.card A + 2*s) := by
  refine FormData.signature_eq _ _ _ (paired_card t s r A) ?_
  rw [← FormData.signature_difference,paired_trace]
  push_cast
  ring

theorem odd_signature (positive : Bool) : (odd t s r A positive).space.gradingSignature =
    (2*t + Fintype.card A + 2*r + (if positive then 1 else 0),
     2*t + Fintype.card A + 2*s + (if positive then 0 else 1)) := by
  refine FormData.signature_eq _ _ _ ?_ ?_
  · rw [Fintype.card_sum,paired_card,Fintype.card_unit]
    cases positive <;> simp <;> omega
  · rw [← FormData.signature_difference,FormData.adjoin_trace,paired_trace]
    cases positive <;> simp <;> ring

end BMSZ.Counting.RealMatrix
