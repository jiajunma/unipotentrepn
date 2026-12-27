import CombUnipotent.Analysis.OpenCellCompactSiegelCover

/-! # Invertibility and continuity from the ambient bilinear form -/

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

def ambientPair (x y : U × D) := W.d x.2 y.2 - W.u x.1 y.1

include hd hj in
omit [FiniteDimensional ℝ Z] in
theorem pair_cont : Continuous fun z : (U × D) × (U × D) ↦ W.ambientPair z.1 z.2 := by
  let e := (WithLp.linearEquiv 2 ℝ (U × D)).symm
  let R := (W.ambient M hj).R
  have he : (fun z : (U × D) × (U × D) ↦ W.ambientPair z.1 z.2) =
      fun z ↦ ⟪R (e z.2),e z.1⟫_ℝ :=
    funext fun z ↦ (W.ambient_form M hj hd (e z.1) (e z.2)).symm
  rw [he]
  exact (R.toContinuousLinearEquiv.continuous.comp
    (e.toContinuousLinearEquiv.continuous.comp continuous_snd)).inner
    (e.toContinuousLinearEquiv.continuous.comp continuous_fst)

include hd hj in
omit [FiniteDimensional ℝ Z] in
theorem pair_bijective (f : (U × D) →L[ℝ] (U × D))
    (h : ∀ x y, W.ambientPair (f x) (f y) = W.ambientPair x y) : Function.Bijective f := by
  let e := (WithLp.linearEquiv 2 ℝ (U × D)).symm
  let R := (W.ambient M hj).R
  have he (x y : U × D) : W.ambientPair x y = ⟪R (e y),e x⟫_ℝ :=
    (W.ambient_form M hj hd (e x) (e y)).symm
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,hy⟩ := (e.trans R).surjective (e x)
    change R (e y) = e x at hy
    have hz := h x y
    rw [hx,he,he,hy,map_zero,inner_zero_right,real_inner_self_eq_norm_sq] at hz
    apply e.injective
    rw [map_zero]
    exact norm_eq_zero.mp (by nlinarith)
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp hi⟩

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
