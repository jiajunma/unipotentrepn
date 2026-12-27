import CombUnipotent.Analysis.OpenCellCompactSiegelProperAmbient

/-! # The matrix images on the two summands -/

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
open ContinuousLinearMap
variable (R : Diagonal Y P T a b)

include R in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
theorem continuous_right [TopologicalSpace H] [TopologicalSpace J]
    (ht : Continuous T) (hb : Continuous b) : Continuous B := by
  have he : B = fun h ↦ (snd ℝ U D).comp ((T (b h)).comp (inr ℝ U D)) := by
    funext h
    exact ContinuousLinearMap.ext fun x ↦ congrArg Prod.snd (R.right h 0 x).symm
  rw [he]
  exact continuous_const.clm_comp ((ht.comp hb).clm_comp continuous_const)

include R in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
theorem continuous_left [TopologicalSpace G] [TopologicalSpace J]
    (ht : Continuous T) (ha : Continuous a) : Continuous A := by
  have he : A = fun g ↦ (fst ℝ U D).comp ((T (a g)).comp (inl ℝ U D)) := by
    funext g
    exact ContinuousLinearMap.ext fun x ↦ congrArg Prod.fst (R.left g x 0).symm
  rw [he]
  exact continuous_const.clm_comp ((ht.comp ha).clm_comp continuous_const)

include R hd hj in
omit [FiniteDimensional ℝ Z] in
theorem closed_right (hI : W.Image i b) : IsClosed (Set.range B) := by
  let embed (f : D →L[ℝ] D) := (inl ℝ U D).comp (fst ℝ U D) +
    (inr ℝ U D).comp (f.comp (snd ℝ U D))
  have emb (f : D →L[ℝ] D) (u : U) (x : D) : embed f (u,x) = (u,f x) := by
    change (u,(0:D)) + ((0:U),f x) = _
    simp
  have hc : Continuous embed := continuous_const.add
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  have he : Set.range B = embed ⁻¹' Set.range T := by
    ext f
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨b h,ContinuousLinearMap.ext fun x ↦ (R.right h x.1 x.2).trans (emb _ _ _).symm⟩
    · rintro ⟨t,ht⟩
      obtain ⟨h,hh⟩ := hI.fixed t (fun u ↦ by rw [ht,emb,map_zero])
      refine ⟨h,ContinuousLinearMap.ext fun x ↦ ?_⟩
      have hx := hh (0,x)
      rw [R.right,ht,emb] at hx
      exact (Prod.mk.inj hx).2
  rw [he]
  exact (W.closed_image M hj hd hI).preimage hc

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
