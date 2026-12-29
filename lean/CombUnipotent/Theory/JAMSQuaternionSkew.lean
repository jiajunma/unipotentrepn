import CombUnipotent.Theory.JAMSQuaternionReality
import CombUnipotent.Theory.JAMSQuaternionPaths

/-! # Recovering quaternionic skew adjoints from the signed equations -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

open Matrix Family
open scoped ComplexConjugate

variable {m : ℕ}

abbrev QuaternionSquare (m : ℕ) := Matrix (Fin m) (Fin m) (Quaternion ℝ)

theorem quaternion_adjoint (x : QuaternionSquare m) :
    quaternionColumns (star x) = (quaternionColumns x)ᴴ := by
  apply Matrix.ext
  intro i j
  simp only [quaternionColumns, quaternionBlocks, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  cases hi : (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)).symm i <;>
    cases hj : (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)).symm j <;>
    apply Complex.ext <;> simp [Matrix.star_apply, Complex.star_def]

/-- Recover the lower blocks from the upper ones, with the minus sign
in the upper right as in the original action. -/
theorem paired_image (Z : Mat (m + m)) (hr : pairedStar Z = Z) :
    ∃ x : QuaternionSquare m, quaternionColumns x = Z := by
  obtain ⟨A, B, C, D, rfl⟩ := complex_four_blocks Z
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  have h (p q : Fin m ⊕ Fin m) := congrArg (fun T : Mat (m + m) ↦ T (e p) (e q)) hr
  have hc : (-B).map conj = C := by
    apply Matrix.ext
    intro i j
    have hh := h (Sum.inr i) (Sum.inl j)
    simp only [pairedStar, exchange, polarity, e, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply] at hh
    simpa using hh
  have hd : A.map conj = D := by
    apply Matrix.ext
    intro i j
    have hh := h (Sum.inr i) (Sum.inr j)
    simp only [pairedStar, exchange, polarity, e, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply] at hh
    simpa using hh
  obtain ⟨x, hx⟩ := quaternion_columns_onto_blocks A (-B)
  refine ⟨x, ?_⟩
  rw [hx, quaternionBlocks, neg_neg, hc, hd]

theorem paired_skew_lift (Z : Mat (m + m)) (h : pairedStar Z = Z ∧ Zᴴ = -Z) :
    ∃ x : QuaternionSquare m, quaternionColumns x = Z ∧ star x = -x := by
  obtain ⟨x, hx⟩ := paired_image Z h.1
  refine ⟨x, hx, quaternion_columns_injective m ?_⟩
  have hn : quaternionColumns (-x) = -quaternionColumns x := by
    simpa only [neg_one_smul] using quaternion_columns_smul (-1 : ℝ) x
  rw [quaternion_adjoint, hn, hx, h.2]

end BMSZ.Theory.Paper.JAMS.Minimal
