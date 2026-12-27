import CombUnipotent.Analysis.OpenCellCompactCayleyProduct

/-! # A transverse chart with differentiable parabolic matrix -/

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
open ContinuousLinearMap Cayley
variable [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  (hI : W.Image i b)

include hj hd hI R in
theorem transverse (hT : IsProperMap T) (hB : IsProperMap B)
    (hk : {g | T g = 1}.Finite) (hk' : {h | B h = 1}.Finite) :
    ∃ S : Extension.Transverse b P T B (W.tangent M),
      HasStrictFDerivAt ((T.comp P.subtype) ∘ S.left) (W.residual M) 0 := by
  obtain ⟨v,hv,hv',hv''⟩ := W.left_matrix M hj hd R hI hT hk
  obtain ⟨u,hu,hu',hu''⟩ := W.right_matrix M hj hd R hI hB hk'
  have hp := product_deriv (N := W.tangent M) (L₀ := W.compressed M)
    (L₁ := W.residual M) (u := u) (v := v) R hv'' hu'' hu hv
  have he : W.residual M + (embed U D).comp (W.compressed M) = (W.tangent M).subtypeL :=
    by
      apply ContinuousLinearMap.ext
      intro x
      apply ContinuousLinearMap.ext
      intro y
      exact sub_add_cancel (x.val y) (embed U D (W.compressed M x) y)
  rw [he] at hp
  obtain ⟨hc⟩ := frame_of_lie (W := U × D) (T := T) (W.ambientForm M) W.extra hT.continuous hk
    (W.ambient_preserves M hd) (fun z ↦ (v z : J)*b (u z)) hp
  exact ⟨⟨v,u,hv,hu,hv',hu',hu''.hasFDerivAt.differentiableAt,hc⟩,hv''⟩
end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
