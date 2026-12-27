import CombUnipotent.Analysis.OpenCellCompactCayleyFactors

/-! # The two germ derivatives add to the identity -/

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
omit [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J] [FiniteDimensional ℝ Z] in
theorem right_matrix (hB : IsProperMap B) (hk : {h | B h = 1}.Finite) :
    ∃ u : W.tangent M → H, u 0 = 1 ∧ ContinuousAt u 0 ∧
      HasStrictFDerivAt (B ∘ u) (W.compressed M) 0 := by
  refine W.right_germ (N := W.tangent M) M hd R hI (W.compressed M) ?_ hB hk
  intro x
  exact W.compressed_mem M hj x
omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] in
include hj hd hI R in
theorem left_matrix (hT : IsProperMap T) (hk : {g | T g = 1}.Finite) :
    ∃ u : W.tangent M → P, u 0 = 1 ∧ ContinuousAt u 0 ∧
      HasStrictFDerivAt ((T.comp P.subtype) ∘ u) (W.residual M) 0 := by
  refine W.left_germ (N := W.tangent M) M hd R hI (W.residual M) ?_ ?_ hT hk
  · intro x
    exact W.residual_mem M hj x
  · intro x
    exact W.residual_flag M x

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
