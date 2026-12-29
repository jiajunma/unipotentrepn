import CombUnipotent.Analysis.NativeRallisReductiveModel

/-! # Derivatives of the represented adjoint curves -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open LinearMap NormedSpace BMSZ.Howe.Scale
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {c : Frame V n} (M : Model G R c)

namespace Model

def path (H : c.lie) : ℝ → G := M.chart.line (c.a.equivFun H)

omit [FiniteDimensional ℝ R] in
theorem path_direction (H : c.lie) : Compact.Direction (M.path H) :=
  M.chart.dir _

omit [FiniteDimensional ℝ R] in
theorem path_inverse (H : c.lie) (t : ℝ) : (M.path H t)⁻¹ = M.path H (-t) := by
  have h := M.path_direction H
  rw [inv_eq_iff_mul_eq_one,← h.add,add_neg_cancel,h.zero]

omit [FiniteDimensional ℝ R] in
theorem path_matrix (H : c.lie) (t : ℝ) :
    M.chart.T (M.path H t) = exp (t • M.matrix H.val) := by
  rw [path,M.chart.spec,M.align]

theorem matrix_variation (H X : c.lie) :
    HasDerivAt (fun t ↦ M.matrix (M.realAd (M.path H t) X).val)
      (M.matrix (c.bracketReal H X).val) 0 := by
  have := FiniteDimensional.completeSpace ℝ R
  have hd (a : R) : HasDerivAt (fun t : ℝ ↦ exp (t • a)) a 0 := by
    simpa only [zero_smul,exp_zero,one_mul] using
      (hasStrictDerivAt_exp_smul_const a (0:ℝ)).hasDerivAt
  simp only [ad_matrix,path_inverse,path_matrix,neg_smul,← smul_neg]
  have h := ((hd (M.matrix H.val)).mul_const (M.matrix X.val)).mul (hd (-M.matrix H.val))
  simpa only [zero_smul,exp_zero,mul_neg,mul_one,one_mul,sub_eq_add_neg,Pi.mul_def,
    Frame.bracketReal,map_neg,map_add,map_mul] using! h

theorem real_variation {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : c.lie →ₗ[ℝ] W) (H X : c.lie) :
    HasDerivAt (fun t ↦ F (M.realAd (M.path H t) X)) (F (c.bracketReal H X)) 0 := by
  let A := M.matrix.toLinearMap.comp c.lie.subtype
  obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective (ker_eq_bot.mpr
    (M.matrix.injective.comp Subtype.val_injective))
  let P := (F.comp B).toContinuousLinearMap
  have h (Y : c.lie) : P (M.matrix Y.val) = F Y :=
    congrArg F (DFunLike.congr_fun hB Y)
  rw [← h (c.bracketReal H X)]
  have e : (fun t ↦ F (M.realAd (M.path H t) X)) =
      P ∘ (fun t ↦ M.matrix (M.realAd (M.path H t) X).val) :=
    funext fun _ ↦ (h _).symm
  rw [e]
  exact P.hasFDerivAt.comp_hasDerivAt 0 (M.matrix_variation H X)

end Model

end BMSZ.Analysis.OpenCell.Reductive
