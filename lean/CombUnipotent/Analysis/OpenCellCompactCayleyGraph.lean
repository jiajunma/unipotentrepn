import CombUnipotent.Analysis.OpenCellCompactCayleyForm

/-! # Adjunction of the graph maps and the extra operators -/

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

omit [FiniteDimensional ℝ Z] in
include hj in
theorem compressed_form (x : D) (u : U) :
    M.form x (Y.j u) = M.form (Y.j (compression Y x)) (Y.j u) := by
  obtain ⟨v,hv⟩ := hj u
  rw [Hyperbolic.Space.form,Hyperbolic.Space.form,hv,real_inner_comm x,real_inner_comm (Y.j (compression Y x))]
  have h := compressed_orth Y x v
  rw [inner_sub_left] at h
  exact sub_eq_zero.mp h

omit [FiniteDimensional ℝ Z] in
include hj in
theorem graph_pair_left (x : U × D) (v : D) :
    W.smallForm M (graphOut Y x) v = W.ambientForm M x (graphIn Y v) := by
  change M.form (x.2 - Y.j x.1) v = M.form x.2 v - M.form (Y.j x.1) (Y.j (compression Y v))
  have h : M.form (Y.j x.1) v = M.form (Y.j x.1) (Y.j (compression Y v)) := by
    rw [M.swap,M.swap (Y.j x.1) (Y.j _),W.compressed_form M hj v]
  rw [← h]
  exact inner_sub_right _ _ _

omit [FiniteDimensional ℝ Z] in
include hj in
theorem graph_pair_right (x : U × D) (v : D) :
    W.smallForm M v (graphOut Y x) = W.ambientForm M (graphIn Y v) x := by
  change M.form v (x.2 - Y.j x.1) = M.form v x.2 - M.form (Y.j (compression Y v)) (Y.j x.1)
  rw [← W.compressed_form M hj v]
  simp only [Hyperbolic.Space.form,map_sub,inner_sub_left]

omit [FiniteDimensional ℝ Z] in
include M in
theorem compressed_extra (n : I) (x : D) :
    compression Y (W.b n x) = W.a n (compression Y x) := by
  obtain ⟨m,hm⟩ := M.transpose n
  apply ext_inner_right ℝ
  intro y
  have hl (u : D) : ⟪u,Y.j y⟫_ℝ = ⟪compression Y u,y⟫_ℝ :=
    (adjoint_inner_left Y.j.toContinuousLinearMap y u).symm
  rw [← hl,← Y.j.inner_map_map (𝕜 := ℝ) (W.a n _),← W.middle,real_inner_comm,hm,W.middle,
    real_inner_comm (Y.j y),hm,W.middle]
  rw [Y.j.inner_map_map]
  exact (adjoint_inner_right Y.j.toContinuousLinearMap (W.a m y) x).symm

omit [FiniteDimensional ℝ Z] in
include M in
theorem graph_extra (n : I) (x : D) : graphIn Y (W.b n x) = W.extra n (graphIn Y x) :=
  Prod.ext (W.compressed_extra M n x) rfl

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem graph_out_extra (n : I) (x : U × D) : graphOut Y (W.extra n x) = W.b n (graphOut Y x) := by
  change W.b n x.2 - Y.j (W.a n x.1) = W.b n (x.2 - Y.j x.1)
  rw [map_sub,W.middle]
end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
