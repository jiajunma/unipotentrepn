import CombUnipotent.Analysis.OpenCellCompactPolarMiddle

/-! # The ambient real form and the simultaneous extra structures -/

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

def aux (i : I) : WithLp 2 (U × D) →ₗ[ℝ] WithLp 2 (U × D) :=
  (WithLp.linearEquiv 2 ℝ _).symm.conj ((W.a i).prodMap (W.b i))

def liftR : WithLp 2 (U × D) ≃ₗ[ℝ] WithLp 2 (U × D) :=
  (WithLp.linearEquiv 2 ℝ _).trans
    ((((W.middleEquiv M hj).trans (LinearEquiv.neg ℝ)).prodCongr M.R).trans
      (WithLp.linearEquiv 2 ℝ _).symm)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
theorem aux_apply (i : I) (x : WithLp 2 (U × D)) :
    (W.aux i x).ofLp = (W.a i x.ofLp.1,W.b i x.ofLp.2) := rfl

omit [FiniteDimensional ℝ Z] in
theorem lift_inner (x y : WithLp 2 (U × D)) :
    ⟪W.liftR M hj x,y⟫_ℝ = ⟪M.R x.ofLp.2,y.ofLp.2⟫_ℝ -
      ⟪M.R (Y.j x.ofLp.1),Y.j y.ofLp.1⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  change ⟪-W.middleEquiv M hj x.ofLp.1,y.ofLp.1⟫_ℝ + ⟪M.R x.ofLp.2,y.ofLp.2⟫_ℝ = _
  rw [inner_neg_left,← Y.j.inner_map_map,W.middle_eq,sub_eq_neg_add]

def ambient : Hyperbolic.Space W.aux where
  R := W.liftR M hj
  sign := M.sign
  flip x y := by
    rw [W.lift_inner,W.lift_inner,M.flip x.ofLp.2,M.flip (Y.j x.ofLp.1),mul_sub]
  adj := M.adj
  involution := M.involution
  compatible i x y := by
    rw [W.lift_inner,W.lift_inner,W.aux_apply,W.aux_apply,← W.middle,← W.middle,
      M.compatible,M.compatible]
  transpose i := by
    obtain ⟨j,h⟩ := M.transpose i
    refine ⟨j,fun x y ↦ ?_⟩
    rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply,W.aux_apply,W.aux_apply,
      ← Y.j.inner_map_map,← W.middle,h,h,W.middle,Y.j.inner_map_map]

include hR in
omit [FiniteDimensional ℝ Z] in
theorem ambient_isometry (x y) :
    ⟪(W.ambient M hj).R x,(W.ambient M hj).R y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪-W.middleEquiv M hj x.ofLp.1,-W.middleEquiv M hj y.ofLp.1⟫_ℝ +
    ⟪M.R x.ofLp.2,M.R y.ofLp.2⟫_ℝ = _
  rw [inner_neg_left,inner_neg_right,neg_neg,hR,W.middle_preserve M hR]

include hd in
omit [FiniteDimensional ℝ Z] in
theorem ambient_form (x y) :
    (W.ambient M hj).form x y = W.d x.ofLp.2 y.ofLp.2 - W.u x.ofLp.1 y.ofLp.1 := by
  change ⟪W.liftR M hj y,x⟫_ℝ = _
  rw [W.lift_inner,hd,W.middle_form M hj hd,← Y.j.inner_map_map,W.middle_eq]
  rfl

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
