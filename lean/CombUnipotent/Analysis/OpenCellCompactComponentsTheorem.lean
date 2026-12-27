import CombUnipotent.Analysis.OpenCellCompactComponentsStationary

/-! # Every component of the angular group has a block-diagonal representative -/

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

include hd hI in
omit [FiniteDimensional ℝ Z] in
theorem components (hc : Continuous T) (hi : Continuous i)
    (hk : {k | T (i k) = 1}.Finite) (ho : Orthogonal T i) : Components i T := by
  intro k
  let R := T.comp i
  suffices h : ∃ t ∈ connectedComponent (1:K),
      ∀ X ∈ W.compactTangent M, Component.score (R (k⁻¹*t) * X) = 0 by
    obtain ⟨t,ht,he⟩ := h
    refine ⟨t,ht,Component.vanishing (T (i (k⁻¹*t))) (T (i ((k⁻¹*t)⁻¹)))
      (ho _) ?_ (he _ (W.variation_tangent M hd ho (k⁻¹*t)))⟩
    intro x
    change (T (i (k⁻¹*t)) * T (i ((k⁻¹*t)⁻¹))) x = x
    rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
    rfl
  apply Component.stationary R (hc.comp hi) Component.score hk (W.compactTangent M) _ k
  intro X hX t
  have h := exp_preserves (W.ambientForm M) W.extra X hX.1 t
  have h' := exp_preserves (euclidean U D) W.extra X hX.2 t
  let L := NormedSpace.exp (t • X)
  let e := LinearEquiv.ofBijective L.toLinearMap (exp_bijective (t • X))
  have hs (v w : U × D) :
      W.d (e v).2 (e w).2 - W.u (e v).1 (e w).1 = W.d v.2 w.2 - W.u v.1 w.1 := by
    rw [← W.ambient_apply M hd,← W.ambient_apply M hd]
    exact h.1 _ _
  obtain ⟨g,hg⟩ := hI.ambient e h.2 hs
  obtain ⟨k,hk⟩ := hI.compact g (by
    intro x y
    rw [hg,hg]
    exact h'.1 x y)
  exact ⟨k,ContinuousLinearMap.ext fun x ↦ (hk x).trans (hg x)⟩

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
