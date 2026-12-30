import CombUnipotent.Theory.JAMSMatrixSkew

/-! # Products and both isometry equations for the bilinear transpose -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_skew_single {f : Family} {n : ℕ} (hc : classicalSize f n) (i j : Fin n) :
    (matrixSkew hc (Matrix.single i j (1 : ℂ))).val = slotVector f i j := by exact skew_difference_single f i j

theorem form_transpose_sub (f : Family) {n : ℕ} (A B : Mat n) :
    formTranspose f (A - B) = formTranspose f A - formTranspose f B := by
  apply Matrix.ext
  intro i j
  simp only [formTranspose, Matrix.of_apply, Matrix.sub_apply, mul_sub]

theorem form_transpose_mul {f : Family} {n : ℕ} (hc : classicalSize f n) (A B : Mat n) :
    formTranspose f (A * B) = formTranspose f B * formTranspose f A := by
  apply gram_cancel_left hc
  calc
    f.gram n * formTranspose f (A * B) = (A * B)ᵀ * f.gram n :=
      form_transpose_gram hc (A * B)
    _ = Bᵀ * Aᵀ * f.gram n := by rw [Matrix.transpose_mul]
    _ = Bᵀ * (Aᵀ * f.gram n) := mul_assoc _ _ _
    _ = Bᵀ * (f.gram n * formTranspose f A) := by
      rw [form_transpose_gram hc A]
    _ = (Bᵀ * f.gram n) * formTranspose f A := (mul_assoc _ _ _).symm
    _ = (f.gram n * formTranspose f B) * formTranspose f A := by
      rw [form_transpose_gram hc B]
    _ = f.gram n * (formTranspose f B * formTranspose f A) := mul_assoc _ _ _

theorem form_transpose_unit {f : Family} {n : ℕ} (hc : classicalSize f n) (g : f.fullGroup n) :
    formTranspose f g.val.val = g.val.inv := by
  apply gram_cancel_left hc
  rw [form_transpose_gram hc]
  have h : g.val.valᵀ * f.gram n * g.val.val = f.gram n := g.property
  simpa only [mul_assoc, g.val.val_inv, mul_one] using
    congrArg (fun x : Mat n => x * g.val.inv) h

theorem form_transpose_skew {f : Family} {n : ℕ} (hc : classicalSize f n) (x : f.Lie n) :
    formTranspose f x.val = -x.val := by
  apply gram_cancel_left hc
  rw [form_transpose_gram hc]
  exact (AdjointSpace.mem_skew_iff _ _).mp x.property

end BMSZ.Theory.Paper.JAMS.Family
