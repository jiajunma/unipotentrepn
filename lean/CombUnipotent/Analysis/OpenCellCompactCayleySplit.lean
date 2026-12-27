import CombUnipotent.Analysis.OpenCellCompactCayleyGraph

/-! # An explicit splitting of the transverse tangent map -/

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

def compressed : W.tangent M →L[ℝ] (D →L[ℝ] D) :=
  ((compL ℝ D (U × D) D) (graphOut Y)).comp
    (((compL ℝ D (U × D) (U × D)).flip (graphIn Y)).comp (W.tangent M).subtypeL)

def embed (U D : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup D] [NormedSpace ℝ D] :
    (D →L[ℝ] D) →L[ℝ] ((U × D) →L[ℝ] (U × D)) :=
  ((compL ℝ (U × D) D (U × D)) (inr ℝ U D)).comp
    ((compL ℝ (U × D) D D).flip (snd ℝ U D))

def residual : W.tangent M →L[ℝ] ((U × D) →L[ℝ] (U × D)) :=
  (W.tangent M).subtypeL - (embed U D).comp (W.compressed M)

omit [FiniteDimensional ℝ Z] in
include hj in
theorem compressed_mem (X : W.tangent M) :
    W.compressed M X ∈ lie (W.smallForm M) W.b := by
  constructor
  · intro x y
    change W.smallForm M (graphOut Y (X.val (graphIn Y x))) y +
      W.smallForm M x (graphOut Y (X.val (graphIn Y y))) = 0
    rw [W.graph_pair_left M hj,W.graph_pair_right M hj]
    exact X.prop.1 _ _
  · intro i x
    change graphOut Y (X.val (graphIn Y (W.b i x))) = W.b i (graphOut Y (X.val (graphIn Y x)))
    rw [W.graph_extra M,X.prop.2,W.graph_out_extra]

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem embed_mem (L : D →L[ℝ] D) (h : L ∈ lie (W.smallForm M) W.b) :
    embed U D L ∈ W.tangent M := by
  constructor
  · intro x y
    change W.smallForm M (L x.2) y.2 - W.smallForm M (Y.j 0) (Y.j y.1) +
      (W.smallForm M x.2 (L y.2) - W.smallForm M (Y.j x.1) (Y.j 0)) = 0
    rw [map_zero,map_zero,LinearMap.zero_apply,map_zero,sub_zero,sub_zero]
    exact h.1 _ _
  · intro n x
    exact Prod.ext (map_zero (W.a n)).symm (h.2 n x.2)

omit [FiniteDimensional ℝ Z] in
include hj in
theorem residual_mem (X : W.tangent M) : W.residual M X ∈ W.tangent M :=
  (W.tangent M).sub_mem X.prop (W.embed_mem M _ (W.compressed_mem M hj X))

omit [FiniteDimensional ℝ Z] in
theorem graph_inclusion (Y : Gram.Witt Q A B Z) (u : U) (z : Z) :
    graphIn Y (Y.j u + Y.l z) = plane Y u z := by
  refine Prod.ext ?_ rfl
  change adjoint Y.j.toContinuousLinearMap (Y.j u + Y.l z) = u
  rw [map_add,Gram.left_inverse,Gram.adjoint_zero Y.j (Y.orth z),add_zero]

omit [FiniteDimensional ℝ Z] in
theorem residual_flag (X : W.tangent M) (v : U × D) (h : v ∈ (planeMap Y).range) :
    W.residual M X v ∈ (planeMap Y).range := by
  obtain ⟨⟨u,z⟩,rfl⟩ := h
  let w := X.val (plane Y u z)
  refine ⟨(w.1,0),?_⟩
  change (w.1,Y.j w.1 + Y.l 0) =
    w - (0,graphOut Y (X.val (graphIn Y (Y.j u + Y.l z))))
  rw [graph_inclusion,map_zero,add_zero]
  exact Prod.ext (sub_zero _).symm (sub_sub_cancel w.2 _).symm
end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
