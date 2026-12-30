import CombUnipotent.Theory.JAMSFormReversal

/-! # Full isometry and infinitesimal equivariance of the skew projection -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_skew_conjugate {f : Family} {n : ℕ} (hc : classicalSize f n) (g : f.fullGroup n) (A
    : Mat n) :
    matrixSkew hc (g.val.val * A * g.val.inv) = onLie g (matrixSkew hc A) := by
  apply Subtype.ext
  change skewDifference f (g.val.val * A * g.val.inv) =
    g.val.val * skewDifference f A * g.val.inv
  have hi : formTranspose f g.val.inv = g.val.val := form_transpose_unit hc g⁻¹
  unfold skewDifference
  rw [form_transpose_mul hc, form_transpose_mul hc, hi, form_transpose_unit hc g]
  simp only [mul_sub, sub_mul, mul_assoc]

theorem matrix_skew_commutator {f : Family} {n : ℕ} (hc : classicalSize f n) (x : f.Lie n) (A : Mat
    n) :
    matrixSkew hc (x.val * A - A * x.val) = ⁅x, matrixSkew hc A⁆ := by
  apply Subtype.ext
  change skewDifference f (x.val * A - A * x.val) =
    x.val * skewDifference f A - skewDifference f A * x.val
  simp only [skewDifference, form_transpose_sub, form_transpose_mul hc,
    form_transpose_skew hc]
  noncomm_ring

theorem matrix_skew_on_lie {f : Family} {n : ℕ} (hc : classicalSize f n) (x : f.Lie n) :
    matrixSkew hc x.val = x + x := by
  apply Subtype.ext
  change x.val - formTranspose f x.val = x.val + x.val
  rw [form_transpose_skew hc x, sub_neg_eq_add]

end BMSZ.Theory.Paper.JAMS.Family
