import CombUnipotent.Theory.JAMSFormTranspose

/-! # Bilinear transpose identities and projected matrix entries -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem form_transpose_gram {f : Family} {n : ℕ} (hc : classicalSize f n) (A : Mat n) :
    f.gram n * formTranspose f A = Aᵀ * f.gram n := by
  apply Matrix.ext
  intro i k
  have h (j : Fin n) :
      (f.gram n * formTranspose f A) i j.rev = (Aᵀ * f.gram n) i j.rev := by
    rw [gram_mul_entry, mul_gram_entry]
    simp only [formTranspose, Matrix.of_apply, Fin.rev_rev, Matrix.transpose_apply]
    rw [gram_reflect_product hc j i]
    linear_combination (gramSign f j * A j i) * gram_sign_sq hc i
  simpa only [Fin.rev_rev] using h k.rev

theorem gram_cancel_left {f : Family} {n : ℕ} (hc : classicalSize f n) {A B : Mat n} (h : f.gram n
    * A = f.gram n * B) :
    A = B := by
  apply Matrix.ext
  intro i j
  have hij := congrArg (fun M : Mat n => M i.rev j) h
  simp only [gram_mul_entry, Fin.rev_rev] at hij
  have hne : gramSign f i.rev ≠ 0 := by
    intro hz
    have hsq := gram_sign_sq hc i.rev
    rw [hz, zero_mul] at hsq
    exact zero_ne_one hsq
  exact mul_left_cancel₀ hne hij

theorem skew_difference_mem {f : Family} {n : ℕ} (hc : classicalSize f n) (A : Mat n) :
    skewDifference f A ∈ skewAdjointMatricesLieSubalgebra (f.gram n) := by
  apply (classical_entry (f := f) _).mpr
  intro i j
  simp only [skewDifference, formTranspose, Matrix.sub_apply, Matrix.of_apply, Fin.rev_rev]
  rw [gram_reflect_product hc i j]
  linear_combination -(gramSign f j * A j.rev i.rev) * gram_sign_sq hc i -
    (gramSign f i * A i j) * gram_sign_sq hc j

theorem skew_difference_add (f : Family) {n : ℕ} (A B : Mat n) :
    skewDifference f (A + B) = skewDifference f A + skewDifference f B := by
  ext i j
  simp only [skewDifference, formTranspose, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply]
  ring

theorem skew_difference_smul (f : Family) {n : ℕ} (z : ℂ) (A : Mat n) :
    skewDifference f (z • A) = z • skewDifference f A := by
  ext i j
  simp only [skewDifference, formTranspose, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem skew_difference_single (f : Family) {n : ℕ} (i j : Fin n) :
    skewDifference f (Matrix.single i j (1 : ℂ)) = slotVector f i j := by
  ext a b
  simp [skewDifference, formTranspose, slotVector, Matrix.single, eq_comm]

end BMSZ.Theory.Paper.JAMS.Family
