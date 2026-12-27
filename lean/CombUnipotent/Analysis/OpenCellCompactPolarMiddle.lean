import CombUnipotent.Analysis.OpenCellCompactPolarDecompose

/-! # The form operator on the nondegenerate middle summand -/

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

def restrict : U →ₗ[ℝ] U := (LinearMap.adjoint Y.j.toLinearMap).comp
  (M.R.toLinearMap.comp Y.j.toLinearMap)

include hj in
omit [FiniteDimensional ℝ Z] in
theorem restrict_eq (x : U) : Y.j (W.restrict M x) = M.R (Y.j x) := by
  obtain ⟨y,hy⟩ := hj x
  change Y.j (LinearMap.adjoint Y.j.toLinearMap (M.R (Y.j x))) = _
  rw [hy]
  exact congrArg Y.j (Gram.left_inverse Y.j _)

include hj in
omit [FiniteDimensional ℝ Z] in
theorem restrict_injective : Function.Injective (W.restrict M) := by
  intro x y h
  have he := congrArg Y.j h
  rw [W.restrict_eq M hj,W.restrict_eq M hj] at he
  exact Y.j.injective (M.R.injective he)

def middleEquiv (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y) : U ≃ₗ[ℝ] U :=
  LinearEquiv.ofBijective (W.restrict M)
    ⟨W.restrict_injective M hj,LinearMap.injective_iff_surjective.mp (W.restrict_injective M hj)⟩

omit [FiniteDimensional ℝ Z] in
theorem middle_eq (x : U) : Y.j (W.middleEquiv M hj x) = M.R (Y.j x) :=
  W.restrict_eq M hj x

include hd in
omit [FiniteDimensional ℝ Z] in
theorem middle_form (x y : U) : W.u x y = ⟪W.middleEquiv M hj y,x⟫_ℝ := by
  rw [← Y.j.inner_map_map,W.middle_eq]
  have h := W.split x y 0 0
  rw [map_zero,add_zero,add_zero,hd] at h
  exact h.symm

include hR in
omit [FiniteDimensional ℝ Z] in
theorem middle_preserve (x y : U) :
    ⟪W.middleEquiv M hj x,W.middleEquiv M hj y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [← Y.j.inner_map_map,W.middle_eq,W.middle_eq,hR,Y.j.inner_map_map]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
