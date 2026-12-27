import CombUnipotent.Analysis.OpenCellCompactSplitProjection

/-! # Auxiliary structures of the two projections -/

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


include M in
omit [FiniteDimensional ℝ U] in
theorem flagProject_op (i : I) (x : D) :
    flagProject Y (W.b i x) = W.b i (flagProject Y x) := by
  obtain ⟨j,hj⟩ := M.transpose i
  have fixed (k : I) (v : D) :
      flagProject Y (W.b k (flagProject Y v)) = W.b k (flagProject Y v) := by
    change flagProject Y (W.b k (Y.l _)) = W.b k (Y.l _)
    rw [W.iso,flagProject_fixed]
  have e : flagProject Y (W.b i x) = flagProject Y (W.b i (flagProject Y x)) := by
    apply ext_inner_right ℝ
    intro y
    rw [flagProject_self,flagProject_self,real_inner_comm (flagProject Y y) (W.b i x),
      real_inner_comm (flagProject Y y) (W.b i (flagProject Y x)),hj,hj,
      ← flagProject_self, fixed]
  exact e.trans (fixed i x)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem transform_op (i : I) : ∃ j, ∀ x, M.R (W.b i x) = W.b j (M.R x) := by
  obtain ⟨j,hj⟩ := M.transpose (M.adj i)
  refine ⟨j,fun x ↦ ?_⟩
  apply ext_inner_right ℝ
  intro y
  rw [M.compatible,hj]

omit [FiniteDimensional ℝ U] in
theorem dualProject_op (i : I) (x : D) :
    W.dualProject M (W.b i x) = W.b i (W.dualProject M x) := by
  obtain ⟨j,hj⟩ := W.transform_op M i
  apply M.R.injective
  rw [W.dualProject_apply,hj,hj,W.dualProject_apply,W.flagProject_op M j]

end Forms
end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
