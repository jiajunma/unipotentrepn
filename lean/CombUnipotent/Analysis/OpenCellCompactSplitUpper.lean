import CombUnipotent.Analysis.OpenCellCompactSplitMiddle

/-! # The remaining infinitesimal action factors through the small parabolic -/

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
variable (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)


include hd hs in
theorem orthogonal_flag (x : D) (h : ∀ z, M.form (Y.l z) x = 0) :
    ∃ z, x = Y.j (compression Y x) + Y.l z := by
  obtain ⟨⟨⟨u,z⟩,v⟩,rfl⟩ := (W.targetFrame M hd hs).surjective x
  have hv : v = 0 := by
    apply ext_inner_right ℝ
    intro y
    have he := h y
    have hh := W.firstTwo_radical M hd y (u,z)
    have hx := M.dual_pair (firstTwo_injective Y) (W.firstTwo_radical M hd) (0,y) v
    simp only [firstTwo_apply,map_zero,zero_add] at hh hx
    rw [W.frame_apply,M.add_right,hh,hx,zero_add] at he
    rw [inner_zero_left]
    exact he
  refine ⟨z,?_⟩
  rw [W.frame_apply,hv]
  simp only [map_zero,add_zero,compression,map_add,Gram.left_inverse,
    Gram.adjoint_zero Y.j (Y.orth z)]

include hd hs in
theorem residual_upper {X : D →L[ℝ] D} (hX : X ∈ lie (W.smallForm M) W.b)
    (hf : ∀ z, ∃ y, X (Y.l z) = Y.l y) (u : U) (z : Z) :
    ∃ w, (X - liftMiddle Y (restrictMiddle Y X)) (Y.j u + Y.l z) = Y.l w := by
  have h (y : Z) : M.form (Y.l y) (X (Y.j u)) = 0 := by
    obtain ⟨w,hw⟩ := hf y
    have he := hX.1 (Y.l y) (Y.j u)
    have hz := W.firstTwo_radical M hd w (u,0)
    simp only [firstTwo_apply,map_zero,zero_add,add_zero] at hz
    change M.form (X (Y.l y)) (Y.j u) + M.form (Y.l y) (X (Y.j u)) = 0 at he
    rwa [hw,hz,zero_add] at he
  obtain ⟨w,hw⟩ := W.orthogonal_flag M hd hs _ h
  obtain ⟨t,ht⟩ := hf z
  refine ⟨w+t,?_⟩
  rw [sub_apply,map_add,map_add,liftMiddle_fixed,liftMiddle_zero,add_zero,ht,
    hw,map_add]
  change _ + _ + _ - Y.j (compression Y (X (Y.j u))) = _
  abel

include hR hj hd hs in
theorem three_parts {X : D →L[ℝ] D} (hX : X ∈ lie (W.smallForm M) W.b) :
    ∃ L ∈ lie (W.smallForm M) W.b ⊓ lie (innerₗ D) W.b,
    ∃ N ∈ lie (W.middleForm M) W.a, ∃ V ∈ lie (W.smallForm M) W.b,
      (∀ u z, ∃ w, V (Y.j u + Y.l z) = Y.l w) ∧ X = L + liftMiddle Y N + V := by
  obtain ⟨L,hL,hf⟩ := W.tangent_flag M hR hd hX
  have hh := (lie (W.smallForm M) W.b).sub_mem hX hL.1
  have hm := W.restrictMiddle_mem M hj hh
  refine ⟨L,hL,_,hm,_,(lie (W.smallForm M) W.b).sub_mem hh
    (W.liftMiddle_mem M hj hm),W.residual_upper M hd hs hh hf,?_⟩
  abel

end Forms
end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
