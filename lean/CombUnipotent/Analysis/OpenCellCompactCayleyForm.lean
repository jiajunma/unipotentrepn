import CombUnipotent.Analysis.OpenCellCompactCayleyCurves

/-! # The two infinitesimal matrix models of the open orbit -/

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

def smallForm : D →ₗ[ℝ] D →ₗ[ℝ] ℝ := ((innerₗ D).comp M.R.toLinearMap).flip

def ambientForm : (U × D) →ₗ[ℝ] (U × D) →ₗ[ℝ] ℝ :=
  (W.smallForm M).compl₁₂ (LinearMap.snd ℝ U D) (LinearMap.snd ℝ U D) -
  (W.smallForm M).compl₁₂ (Y.j.toLinearMap.comp (LinearMap.fst ℝ U D))
    (Y.j.toLinearMap.comp (LinearMap.fst ℝ U D))

def extra (i : I) : U × D →ₗ[ℝ] U × D := (W.a i).prodMap (W.b i)

def tangent := lie (W.ambientForm M) W.extra

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
include hd in
theorem small_apply (x y : D) : W.smallForm M x y = W.d x y := (hd x y).symm

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
include hd in
theorem ambient_apply (x y : U × D) :
    W.ambientForm M x y = W.d x.2 y.2 - W.u x.1 y.1 := by
  change W.smallForm M x.2 y.2 - W.smallForm M (Y.j x.1) (Y.j y.1) = _
  rw [W.small_apply M hd,W.small_apply M hd]
  have h := W.split x.1 y.1 0 0
  rw [map_zero,add_zero,add_zero] at h
  rw [h]

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
include hd in
theorem ambient_preserves (t : J) : Cayley.group (W.ambientForm M) W.extra (T t) := by
  refine ⟨?_,(fun i ↦ W.commute i t)⟩
  intro x y
  rw [W.ambient_apply M hd,W.ambient_apply M hd,W.preserve]

def compression (Y : Gram.Witt Q A B Z) := adjoint Y.j.toContinuousLinearMap

def graphIn (Y : Gram.Witt Q A B Z) : D →L[ℝ] (U × D) :=
  (compression Y).prod (ContinuousLinearMap.id ℝ D)

def graphOut (Y : Gram.Witt Q A B Z) : (U × D) →L[ℝ] D :=
  snd ℝ U D - Y.j.toContinuousLinearMap.comp (fst ℝ U D)

omit [FiniteDimensional ℝ Z] in
theorem compressed_orth (Y : Gram.Witt Q A B Z) (x : D) (u : U) :
    ⟪x - Y.j (compression Y x),Y.j u⟫_ℝ = 0 := by
  rw [inner_sub_left,Y.j.inner_map_map]
  exact sub_eq_zero.mpr (adjoint_inner_left Y.j.toContinuousLinearMap u x).symm
end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
