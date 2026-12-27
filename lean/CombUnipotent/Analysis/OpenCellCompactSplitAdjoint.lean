import CombUnipotent.Analysis.OpenCellCompactHaarChart

/-! # The compact involution of the target tangent algebra -/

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


variable {X : D →L[ℝ] D}

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
theorem tangent_adjoint_op (hX : X ∈ lie (W.smallForm M) W.b) (i : I) (x : D) :
    adjoint X (W.b i x) = W.b i (adjoint X x) := by
  obtain ⟨j,hj⟩ := M.transpose i
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,real_inner_comm,hj,← hX.2,
    real_inner_comm y (W.b i _),hj,adjoint_inner_right,real_inner_comm]

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
theorem tangent_adjoint_eq (hX : X ∈ lie (W.smallForm M) W.b) (x : D) :
    adjoint X (M.R x) = -M.R (X x) := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,inner_neg_left]
  exact eq_neg_of_add_eq_zero_left (hX.1 y x)

include hR in
omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
theorem tangent_adjoint (hX : X ∈ lie (W.smallForm M) W.b) :
    adjoint X ∈ lie (W.smallForm M) W.b := by
  refine ⟨?_,W.tangent_adjoint_op M hX⟩
  intro x y
  obtain ⟨x,rfl⟩ := M.R.surjective x
  obtain ⟨y,rfl⟩ := M.R.surjective y
  change ⟪M.R (M.R y),adjoint X (M.R x)⟫_ℝ +
    ⟪M.R (adjoint X (M.R y)),M.R x⟫_ℝ = 0
  rw [W.tangent_adjoint_eq M hX,W.tangent_adjoint_eq M hX,
    map_neg,inner_neg_left,inner_neg_right,hR,hR,← neg_add]
  exact neg_eq_zero.mpr (hX.1 x y)

include hR in
omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
theorem tangent_skew (hX : X ∈ lie (W.smallForm M) W.b) :
    X-adjoint X ∈ lie (W.smallForm M) W.b ⊓ lie (innerₗ D) W.b := by
  have he := (lie (W.smallForm M) W.b).sub_mem hX (W.tangent_adjoint M hR hX)
  refine ⟨he,?_,he.2⟩
  intro x y
  change ⟪X x-adjoint X x,y⟫_ℝ + ⟪x,X y-adjoint X y⟫_ℝ = 0
  rw [inner_sub_left,inner_sub_right,adjoint_inner_left,adjoint_inner_right]
  abel

end Forms
end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
