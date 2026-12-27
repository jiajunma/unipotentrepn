import CombUnipotent.Analysis.OpenCellCompactSplitAdjoint

/-! # The isotropic projection and its adjoint for the invariant form -/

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


def flagProject (Y : Gram.Witt Q A B Z) : D →L[ℝ] D :=
  Y.l.toContinuousLinearMap.comp (adjoint Y.l.toContinuousLinearMap)

def dualProject : D →L[ℝ] D :=
  (M.R.symm.toLinearMap.toContinuousLinearMap).comp
    ((flagProject Y).comp M.R.toLinearMap.toContinuousLinearMap)

omit [FiniteDimensional ℝ U] in
theorem flagProject_fixed (Y : Gram.Witt Q A B Z) (z : Z) :
    flagProject Y (Y.l z) = Y.l z := by
  change Y.l (adjoint Y.l.toContinuousLinearMap (Y.l z)) = _
  rw [Gram.left_inverse]

omit [FiniteDimensional ℝ U] in
theorem flagProject_self (Y : Gram.Witt Q A B Z) (x y : D) :
    ⟪flagProject Y x,y⟫_ℝ = ⟪x,flagProject Y y⟫_ℝ := by
  rw [flagProject,comp_apply,comp_apply,← adjoint_inner_right,adjoint_inner_left]

omit [FiniteDimensional ℝ U] in
theorem dualProject_apply (x : D) :
    M.R (W.dualProject M x) = flagProject Y (M.R x) :=
  M.R.apply_symm_apply _

omit [FiniteDimensional ℝ U] in
theorem flagProject_pair (x y : D) :
    W.smallForm M (flagProject Y x) y = W.smallForm M x (W.dualProject M y) := by
  change ⟪M.R y,flagProject Y x⟫_ℝ = ⟪M.R (W.dualProject M y),x⟫_ℝ
  rw [W.dualProject_apply,flagProject_self]

omit [FiniteDimensional ℝ U] in
theorem dualProject_pair (x y : D) :
    W.smallForm M (W.dualProject M x) y = W.smallForm M x (flagProject Y y) := by
  change M.form _ _ = M.form _ _
  rw [M.swap,M.swap x (flagProject Y y)]
  exact congrArg (M.sign * ·) (W.flagProject_pair M y x).symm

include hR in
omit [FiniteDimensional ℝ U] in
theorem dualProject_self (x y : D) :
    ⟪W.dualProject M x,y⟫_ℝ = ⟪x,W.dualProject M y⟫_ℝ := by
  rw [← hR,← hR x,W.dualProject_apply,W.dualProject_apply,flagProject_self]

include hd in
omit [FiniteDimensional ℝ U] in
theorem dualProject_zero (z : Z) :
    W.dualProject M (Y.l z) = 0 := by
  apply M.R.injective
  rw [W.dualProject_apply,map_zero]
  change Y.l (adjoint Y.l.toContinuousLinearMap (M.R (Y.l z))) = 0
  rw [Gram.adjoint_zero,map_zero]
  intro w
  change M.form (Y.l w) (Y.l z) = 0
  simpa only [firstTwo_apply,map_zero,zero_add] using W.firstTwo_radical M hd w (0,z)

end Forms
end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
