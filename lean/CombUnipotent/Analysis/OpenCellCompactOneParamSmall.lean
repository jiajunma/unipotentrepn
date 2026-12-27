import CombUnipotent.Analysis.OpenCellCompactOneParamAll

/-! # The product chart of the target classical group -/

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
variable [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  (hI : W.Image i b)

omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
include hd R in
theorem small_preserves (g : H) : Cayley.group (W.smallForm M) W.b (B g) := by
  constructor
  · intro x y
    have h := W.preserve (b g) (0,x) (0,y)
    rw [R.right,R.right] at h
    rw [W.small_apply M hd,W.small_apply M hd]
    exact sub_left_inj.mp h
  · intro n x
    have h := W.commute n (b g) (0,x)
    rw [R.right,R.right] at h
    exact congrArg Prod.snd h

variable [LocallyCompactSpace H] [SecondCountableTopology H]

omit [IsTopologicalGroup J] [T2Space J] [FiniteDimensional ℝ Z] in
include hd hj R hI in
theorem target_chart (hc : Continuous T) (hb : Continuous b)
    (hk : {h | B h = 1}.Finite) :
    ∃ u : lie (W.smallForm M) W.b → H, Extension.Product {d | Direction d} u ∧
      Nonempty (Extension.MatrixFrame B u) := by
  have hB := proper_matrix B (continuous_right R hc hb) (W.closed_right M hj hd R hI)
    hk.isCompact
  apply full_chart B (lie (W.smallForm M) W.b) hk _ hB
  · have ht : Tendsto B (𝓝 1) (𝓝 1) := by simpa using hB.continuous.tendsto 1
    filter_upwards [ht.eventually near_read] with g hg
    exact group_back _ _ _ (W.small_preserves M hd R g) hg.1
  · intro X hX t
    have h := exp_preserves _ _ X hX t
    let L := NormedSpace.exp (t • X)
    let e := LinearEquiv.ofBijective L.toLinearMap (exp_bijective (t • X))
    have he (v w) : W.d (e v) (e w) = W.d v w := by
      rw [← W.small_apply M hd,← W.small_apply M hd]
      exact h.1 _ _
    obtain ⟨g,hg⟩ := hI.full R e h.2 he
    exact ⟨g,ContinuousLinearMap.ext hg⟩
end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
