import CombUnipotent.Analysis.OpenCellCompactSplitExp

/-! # Exponentials of the middle block -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Diagonal
variable {I : Type*}


namespace Forms
variable (W : Forms Y T I) (M : Hyperbolic.Space W.b)
  (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y)
  (hd : ∀ x y, W.d x y = M.form x y)
variable {K : Type*} [Group K] {i : K →* J}
  (R : Diagonal Y P T a b)
open ContinuousLinearMap Cayley OneParam
variable (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)


open NormedSpace

omit [FiniteDimensional ℝ Z] in
theorem power_middle (Y : Gram.Witt Q A B Z) (X : U →L[ℝ] U) (s : ℝ) (v : D) (n : ℕ) :
    ((s • liftMiddle Y X)^(n+1)) v = Y.j (((s • X)^(n+1)) (compression Y v)) := by
  induction n with
  | zero => simp only [zero_add,pow_one,smul_apply,map_smul]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' (s • X),mul_def,mul_def,comp_apply,comp_apply,ih,
      smul_apply,smul_apply,liftMiddle_fixed,map_smul]

theorem exp_diff (X : D →L[ℝ] D) (v : D) :
    HasSum (fun n : ℕ ↦ ((↑(n+1).factorial : ℝ)⁻¹) • ((X^(n+1)) v)) (exp X v - v) := by
  have := FiniteDimensional.completeSpace ℝ D
  have he := (ContinuousLinearMap.apply ℝ D v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X)
  have ht := (hasSum_nat_add_iff' 1).mpr he
  simp only [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,
    one_smul,apply_apply,smul_apply] at ht
  exact ht

omit [FiniteDimensional ℝ Z] in
theorem exp_middle (Y : Gram.Witt Q A B Z) {X : U →L[ℝ] U}
    {d : ℝ → G} (he : ∀ t, A (d t) = exp (t • X)) (t : ℝ) :
    B (m (d t)) = exp (t • liftMiddle Y X) := by
  apply ContinuousLinearMap.ext
  intro v
  have h₁ := exp_diff (t • liftMiddle Y X) v
  have h₂ := Y.j.toContinuousLinearMap.hasSum (exp_diff (t • X) (compression Y v))
  simp only [power_middle] at h₁
  simp only [map_smul,LinearIsometry.coe_toContinuousLinearMap] at h₂
  have h := h₂.unique h₁
  rw [← extend_action Y,he,extend_apply]
  rw [map_sub] at h
  change Y.j (exp (t • X) (compression Y v)) + (v - Y.j (compression Y v)) = _
  rw [← sub_add_cancel (Y.j (exp (t • X) (compression Y v))) (Y.j (compression Y v)),h]
  abel

end Forms
end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
