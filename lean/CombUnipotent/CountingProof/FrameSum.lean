import CombUnipotent.CountingProof.FrameFactor

/-! # Positive frames on the signed direct sum

The row order is the signed order of the product space. The column
order first lists the positive frame of the first space, then that of
the second. With these orders, both upper determinants multiply.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {b g : GroupLabel}

def cols (b g : GroupLabel) : PIndex b ⊕ PIndex g ≃ PIndex (ambient false b g) :=
  finSumFinEquiv

def rows (b g : GroupLabel) : NIndex b ⊕ NIndex g ≃ NIndex (ambient false b g) :=
  finSumFinEquiv

def matrixSum (X : Rect b) (Y : Rect g) : Rect (ambient false b g) :=
  (fromBlocks X 0 0 Y).submatrix (axes false b g).symm (cols b g).symm

theorem pos_axis (b g : GroupLabel) (i : PIndex b ⊕ PIndex g) :
    Sum.inl (cols b g i) =
      axes false b g (Sum.map Sum.inl Sum.inl i) := by cases i <;> rfl

theorem neg_axis (b g : GroupLabel) (i : NIndex b ⊕ NIndex g) :
    Sum.inr (rows b g i) =
      axes false b g (Sum.map Sum.inr Sum.inr i) := by cases i <;> rfl

theorem upper_sum (X : Rect b) (Y : Rect g) :
    upper (matrixSum X Y) =
      (fromBlocks (upper X) 0 0 (upper Y)).submatrix (cols b g).symm (cols b g).symm := by
  ext i j
  obtain ⟨i, rfl⟩ := (cols b g).surjective i
  obtain ⟨j, rfl⟩ := (cols b g).surjective j
  simp only [upper, matrixSum, submatrix_apply, id_eq, pos_axis, Equiv.symm_apply_apply]
  cases i <;> cases j <;> rfl

theorem lower_sum (X : Rect b) (Y : Rect g) :
    lower (matrixSum X Y) =
      (fromBlocks (lower X) 0 0 (lower Y)).submatrix (rows b g).symm (cols b g).symm := by
  ext i j
  obtain ⟨i, rfl⟩ := (rows b g).surjective i
  obtain ⟨j, rfl⟩ := (cols b g).surjective j
  simp only [lower, matrixSum, submatrix_apply, id_eq, neg_axis, Equiv.symm_apply_apply]
  cases i <;> cases j <;> rfl

theorem left_sum (X : Rect b) (Y : Rect g) (v : PIndex (ambient false b g) → ℂ) :
    left (matrixSum X Y *ᵥ v) = X *ᵥ (v ∘ cols b g ∘ Sum.inl) := by
  funext i
  simp [Standard.UnitaryBlocks.left, matrixSum, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]

theorem right_sum (X : Rect b) (Y : Rect g) (v : PIndex (ambient false b g) → ℂ) :
    right (matrixSum X Y *ᵥ v) = Y *ᵥ (v ∘ cols b g ∘ Sum.inr) := by
  funext i
  simp [Standard.UnitaryBlocks.right, matrixSum, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]

theorem sum_positive (X : Frame b) (Y : Frame g) : Positive (matrixSum X.val Y.val) := by
  intro v hv
  rw [split_form, left_sum, right_sum, Complex.add_re]
  let x := v ∘ cols b g ∘ Sum.inl
  let y := v ∘ cols b g ∘ Sum.inr
  have hn : x = 0 → y ≠ 0 := by
    intro hx hy
    apply hv
    funext i
    obtain ⟨i, rfl⟩ := (cols b g).surjective i
    cases i with
    | inl j => exact congrFun hx j
    | inr j => exact congrFun hy j
  by_cases hx : x = 0
  · have ht := Y.property _ (hn hx)
    change 0 < (Q b (X.val *ᵥ x) (X.val *ᵥ x)).re + _
    simpa [hx, Q] using ht
  · have ht := X.property x hx
    by_cases hy : y = 0
    · change 0 < _ + (Q g (Y.val *ᵥ y) (Y.val *ᵥ y)).re
      simpa [hy, Q] using ht
    · exact add_pos ht (Y.property y hy)

def frameSum (X : Frame b) (Y : Frame g) : Frame (ambient false b g) :=
  ⟨_, sum_positive X Y⟩

theorem weight_sum (X : Frame b) (Y : Frame g) :
    weight (frameSum X Y) = weight X * weight Y := by
  change (upper (matrixSum X.val Y.val)).det = _
  rw [upper_sum, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]
  rfl

theorem move_sum (a : group b) (d : group g) (X : Frame b) (Y : Frame g) :
    move (merge false (by simp) (a, d)) (frameSum X Y) = frameSum (move a X) (move d Y) := by
  apply Subtype.ext
  simp [move, frameSum, matrixSum, merge_matrix, Standard.UnitaryBlocks.diagonal, submatrix_mul_equiv,
    fromBlocks_multiply]

end BMSZ.Counting.Metaplectic
