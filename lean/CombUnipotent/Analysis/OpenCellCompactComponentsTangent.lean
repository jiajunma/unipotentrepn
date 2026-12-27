import CombUnipotent.Analysis.OpenCellCompactComponentsMaximum

/-! # Off-diagonal variations belong to the compact tangent space -/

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
variable [TopologicalSpace J] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  (hI : W.Image i b)

include hd in
omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U]
  [TopologicalSpace K] [TopologicalSpace J] [IsTopologicalGroup K] [T2Space K]
  [CompactSpace K] in
theorem variation_tangent (ho : Orthogonal T i) (k : K) :
    Component.variation (T (i k)) (T (i k⁻¹)) ∈ W.compactTangent M := by
  have h₁ (x y : U × D) :
      W.ambientForm M (x.1,0) y = W.ambientForm M x (y.1,0) := by
    simp [ambientForm]
  have h₂ (x y : U × D) :
      W.ambientForm M (0,x.2) y = W.ambientForm M x (0,y.2) := by
    simp [ambientForm]
  have he (x : U × D) : T (i k) (T (i k⁻¹) x) = x := by
    change (T (i k) * T (i k⁻¹)) x = x
    rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
    rfl
  have hc (j : I) := Component.aux _ _ _ _ (W.commute j (i k)) (W.commute j (i k⁻¹))
  exact ⟨⟨Component.skew _ h₁ h₂ _ _ (W.ambient_preserves M hd _).1 he,hc⟩,
    ⟨Component.skew (euclidean U D) (by simp [euclidean]) (by simp [euclidean])
      _ _ (ho k) he,hc⟩⟩

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
