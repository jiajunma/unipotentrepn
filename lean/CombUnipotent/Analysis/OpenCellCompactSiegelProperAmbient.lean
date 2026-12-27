import CombUnipotent.Analysis.OpenCellCompactSiegelGroup

/-! # The full ambient matrix group has closed image -/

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

variable (hI : W.Image i b)

include hd hj hI in
omit [FiniteDimensional ℝ Z] in
theorem closed_image : IsClosed (Set.range T) := by
  let op (n : I) := (W.a n).prodMap (W.b n)
  have hp : Set.range T =
      (⋂ x, ⋂ y, {f | W.ambientPair (f x) (f y) = W.ambientPair x y}) ∩
      ⋂ n, ⋂ x, {f | f (op n x) = op n (f x)} := by
    ext f
    simp only [Set.mem_range,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨W.preserve g,fun n ↦ W.commute n g⟩
    · rintro ⟨h,hn⟩
      let e := LinearEquiv.ofBijective f.toLinearMap (W.pair_bijective M hj hd f h)
      obtain ⟨t,ht⟩ := hI.ambient e hn h
      exact ⟨t,ContinuousLinearMap.ext ht⟩
  rw [hp]
  apply IsClosed.inter
  · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq ((W.pair_cont M hj hd).comp
        ((continuous_id.clm_apply continuous_const).prodMk (continuous_id.clm_apply continuous_const)))
        continuous_const
  · exact isClosed_iInter fun n ↦ isClosed_iInter fun x ↦
      isClosed_eq (continuous_id.clm_apply continuous_const)
        ((op n).continuous_of_finiteDimensional.comp (continuous_id.clm_apply continuous_const))

theorem proper_matrix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace J] [IsTopologicalGroup J] [LocallyCompactSpace J]
    [SecondCountableTopology J] (T : J →* (V →L[ℝ] V)) (hc : Continuous T)
    (ho : IsClosed (Set.range T)) (hk : IsCompact {x | T x = 1}) : IsProperMap T :=
  Siegel.proper T hc ho hk

include hd hj hI in
omit [FiniteDimensional ℝ Z] in
theorem proper_ambient [TopologicalSpace J] [IsTopologicalGroup J] [LocallyCompactSpace J]
    [SecondCountableTopology J] (hc : Continuous T) (hk : IsCompact {x | T x = 1}) :
    IsProperMap T := by
  exact proper_matrix T hc (W.closed_image M hj hd hI) hk

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
