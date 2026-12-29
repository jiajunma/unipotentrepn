import CombUnipotent.Analytic.MatrixRaising

/-! # Coordinates of the canonical principal string -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_string_diagonal (n : ℕ) (i : Fin (n+1)) :
    standardDiagonal (n + 1) i = (twice i : ℂ) := by
  simp only [standardDiagonal, StringSpace.twice]
  push_cast
  ring

theorem matrix_string_neutral (n : ℕ) :
    Matrix.toLin' (matrixPrincipal (n + 1)) = neutral (V := ℂ) n := by
  apply LinearMap.ext
  intro x
  funext i
  simp [matrixPrincipal, Matrix.mulVec_diagonal, StringSpace.neutral_apply,
    standardDiagonal, twice, smul_eq_mul] <;> push_cast <;> ring

theorem matrix_string_lower_initial (n : ℕ) (j : Fin (n+1)) :
    matrixLowering (n+1) 0 j = 0 := by
  simp only [matrixLowering, LinearMap.toMatrix'_apply, StringSpace.lowering_zero]

theorem matrix_string_empty_kernel :
    finrank ℂ (ker (Matrix.toLin' (matrixRaising 0))) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa [finrank_pi, Fintype.card_fin] using
    (Submodule.finrank_le (ker (Matrix.toLin' (matrixRaising 0))))

theorem matrix_string_extremal (n : ℕ) :
    matrixRaising (n + 1) ^ n ≠ 0 := by
  intro h
  have h' := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ =>
    Matrix.toLinAlgEquiv' A) h
  simp only [map_pow, map_zero] at h'
  have hs : Matrix.toLinAlgEquiv' (matrixRaising (n + 1)) =
      shift (V := ℂ) n := by
    change Matrix.toLin' (LinearMap.toMatrix' (shift (V := ℂ) n)) =
      shift (V := ℂ) n
    simp
  rw [hs] at h'
  have hv := DFunLike.congr_fun h' (slot (Fin.last n) (1 : ℂ))
  rw [StringSpace.ends] at hv
  have hv0 := congrFun hv (0 : Fin (n + 1))
  simpa [slot] using hv0

theorem matrix_string_zero_rank (n : ℕ) :
    matrixPowerRank (matrixRaising n) 0 = n := by
  unfold matrixPowerRank
  rw [BMSZ.Orbit.rank_zero]
  simp [finrank_pi, Fintype.card_fin]

theorem matrix_string_upper (n : ℕ) (i j : Fin (n+1)) :
    matrixRaising (n+1) i j = if i.val + 1 = j.val then 1 else 0 := by
  rw [matrixRaising, LinearMap.toMatrix'_apply]
  cases i using Fin.lastCases with
  | last =>
    rw [StringSpace.last, Fin.val_last, if_neg (by omega)]
  | cast k =>
    rw [StringSpace.cast]
    simp [Pi.single_apply, Fin.ext_iff]

theorem matrix_string_lower (n : ℕ) (i : Fin n) (j : Fin (n+1)) :
    matrixLowering (n+1) i.succ j = if i.castSucc = j then factor i else 0 := by
  rw [matrixLowering, LinearMap.toMatrix'_apply, StringSpace.lowering_succ]
  by_cases h : i.castSucc = j <;> simp [Pi.single_apply, h, smul_eq_mul]

theorem matrix_string_commutator (n : ℕ) :
    ⁅matrixRaising (n + 1), matrixLowering (n + 1)⁆ = matrixPrincipal (n+1) := by
  let L := (@lieEquivMatrix' ℂ _ (Fin (n + 1)) _ _).symm
  apply L.injective
  change L ⁅matrixRaising (n + 1), matrixLowering (n + 1)⁆ =
    L (matrixPrincipal (n + 1))
  rw [L.map_lie]
  have hr : L (matrixRaising (n + 1)) = shift (V := ℂ) n := by
    change Matrix.toLin' (LinearMap.toMatrix' (shift (V := ℂ) n)) = _
    simp
  have hl : L (matrixLowering (n + 1)) = lowering (V := ℂ) n := by
    change Matrix.toLin' (LinearMap.toMatrix' (lowering (V := ℂ) n)) = _
    simp
  rw [hr, hl]
  apply LinearMap.ext
  intro x
  change shift n (lowering n x) - lowering n (shift n x) =
    Matrix.mulVec (Matrix.diagonal (standardDiagonal (n + 1))) x
  rw [StringSpace.ef]
  funext i
  rw [Matrix.mulVec_diagonal, StringSpace.neutral_apply, smul_eq_mul]
  unfold standardDiagonal twice
  push_cast
  ring

theorem matrix_string_empty :
    Triple (matrixPrincipal 0) (matrixRaising 0) (matrixLowering 0) := by
  right
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end BMSZ.Counting.Analytic
