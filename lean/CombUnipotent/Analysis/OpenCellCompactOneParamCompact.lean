import CombUnipotent.Analysis.OpenCellCompactOneParamSmall

/-! # The product chart on the compact subgroup -/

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

def euclidean (U D : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] :
    (U × D) →ₗ[ℝ] (U × D) →ₗ[ℝ] ℝ :=
  (innerₗ U).compl₁₂ (LinearMap.fst ℝ U D) (LinearMap.fst ℝ U D) +
  (innerₗ D).compl₁₂ (LinearMap.snd ℝ U D) (LinearMap.snd ℝ U D)

def compactTangent := W.tangent M ⊓ lie (euclidean U D) W.extra

def Orthogonal (T : J →* ((U × D) →L[ℝ] (U × D))) (i : K →* J) : Prop :=
  ∀ k x y, euclidean U D (T (i k) x) (T (i k) y) = euclidean U D x y

include hd hI in
omit [FiniteDimensional ℝ Z] in
theorem compact_chart (hc : Continuous T) (hi : Continuous i)
    (hk : {k | T (i k) = 1}.Finite) (ho : Orthogonal T i) :
    ∃ u : W.compactTangent M → K, Extension.Product {d | Direction d} u ∧
      Nonempty (Extension.MatrixFrame (T.comp i) u) := by
  let R := T.comp i
  have hR : IsProperMap R := (hc.comp hi).isProperMap
  apply full_chart (W := U × D) R (W.compactTangent M) hk _ hR
  · have ht : Tendsto R (𝓝 1) (𝓝 1) := by simpa using hR.continuous.tendsto 1
    filter_upwards [ht.eventually (Cayley.near_read (R := (U × D) →L[ℝ] (U × D)))] with k hg
    exact ⟨group_back (W.ambientForm M) W.extra (T (i k)) (W.ambient_preserves M hd (i k)) hg.1,
      group_back (euclidean U D) W.extra (T (i k)) ⟨ho k,(W.ambient_preserves M hd (i k)).2⟩ hg.1⟩
  · intro X hX t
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
