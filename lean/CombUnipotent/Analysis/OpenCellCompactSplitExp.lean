import CombUnipotent.Analysis.OpenCellCompactSplitUpper

/-! # An infinitesimal upper action exponentiates into the small parabolic -/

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
variable {V : D →L[ℝ] D} (hV : ∀ u z, ∃ w, V (Y.j u + Y.l z) = Y.l w)

include hV in
omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem power_upper (t : ℝ) (u : U) (z : Z) (n : ℕ) :
    ((t • V)^(n+1)) (Y.j u+Y.l z) ∈ Y.l.toLinearMap.range := by
  have h (x y) : (t • V) (Y.j x+Y.l y) ∈ Y.l.toLinearMap.range := by
    obtain ⟨w,hw⟩ := hV x y
    exact Submodule.smul_mem _ _ (show V (Y.j x+Y.l y) ∈ Y.l.toLinearMap.range from ⟨w,hw.symm⟩)
  induction n with
  | zero => rw [zero_add,pow_one]; exact h u z
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    rw [pow_succ',mul_def,comp_apply,← hw]
    simpa using h 0 w

include hV in
omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] in
theorem exp_upper (t : ℝ) (u : U) (z : Z) :
    ∃ w, exp (t • V) (Y.j u+Y.l z) = Y.j u+Y.l w := by
  let x := Y.j u+Y.l z
  have := FiniteDimensional.completeSpace ℝ D
  have he := (ContinuousLinearMap.apply ℝ D x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • V))
  have ht := (hasSum_nat_add_iff' 1).mpr he
  simp only [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,
    one_smul,apply_apply,smul_apply] at ht
  have hm : exp (t • V) x - x ∈ Y.l.toLinearMap.range := by
    apply Y.l.toLinearMap.range.isClosed_of_finiteDimensional.mem_of_tendsto ht.tendsto_sum_nat
    exact Eventually.of_forall (fun n ↦ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (power_upper hV t u z i))
  obtain ⟨w,hw⟩ := hm
  refine ⟨w+z,?_⟩
  change Y.l w = _ at hw
  rw [map_add Y.l,hw]
  unfold x
  abel

variable (C : Stabilizers Y i₁ j₁) (hk : ∀ g, (∀ u, A g u = u) → ∃ s, m g = η s)

include hV R C hk in
omit [FiniteDimensional ℝ Z] in
theorem exp_small {d : ℝ → H} (he : ∀ t, B (d t) = exp (t • V)) :
    ∃ p, d = η ∘ p := by
  have hm (t) : ∃ s, d t = η s := by
    apply (R.stabilizer C hk (d t)).mp
    apply (R.flag _).mpr
    intro u z
    obtain ⟨w,hw⟩ := exp_upper hV t u z
    exact ⟨u,w,by simp only [plane,R.right,he,hw]⟩
  choose p hp using hm
  exact ⟨p,funext hp⟩

end Forms
end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
