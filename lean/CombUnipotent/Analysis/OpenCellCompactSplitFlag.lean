import CombUnipotent.Analysis.OpenCellCompactSplitAux

/-! # Splitting off compact directions from the infinitesimal flag action -/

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

def flagPart (X : D →L[ℝ] D) : D →L[ℝ] D :=
  X.comp (flagProject Y) + (W.dualProject M).comp X -
    (W.dualProject M).comp (X.comp (flagProject Y))

omit [FiniteDimensional ℝ U] in
theorem flagPart_apply (X : D →L[ℝ] D) (x : D) :
    W.flagPart M X x = X (flagProject Y x) + W.dualProject M (X x) -
      W.dualProject M (X (flagProject Y x)) := rfl

omit [FiniteDimensional ℝ U] in
theorem flagPart_mem (hX : X ∈ lie (W.smallForm M) W.b) :
    W.flagPart M X ∈ lie (W.smallForm M) W.b := by
  constructor
  · intro x y
    simp only [W.flagPart_apply,map_sub,map_add,LinearMap.add_apply,LinearMap.sub_apply,
      W.dualProject_pair,← W.flagProject_pair]
    linear_combination hX.1 (flagProject Y x) y + hX.1 x (flagProject Y y) -
      hX.1 (flagProject Y x) (flagProject Y y)
  · intro i x
    rw [W.flagPart_apply,W.flagPart_apply,W.flagProject_op M,hX.2,hX.2,
      W.dualProject_op,W.dualProject_op,map_sub,map_add]

include hd hR in
omit [FiniteDimensional ℝ U] in
theorem flagPart_adjoint (X : D →L[ℝ] D) (z : Z) :
    adjoint (W.flagPart M X) (Y.l z) = flagProject Y (adjoint X (Y.l z)) := by
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left,flagProject_self,adjoint_inner_left,W.flagPart_apply,
    inner_sub_right,inner_add_right,← W.dualProject_self M hR,← W.dualProject_self M hR,
    W.dualProject_zero M hd,inner_zero_left,inner_zero_left,sub_zero,add_zero]

include hd hR in
omit [FiniteDimensional ℝ U] in
theorem tangent_flag (hX : X ∈ lie (W.smallForm M) W.b) :
    ∃ L ∈ lie (W.smallForm M) W.b ⊓ lie (innerₗ D) W.b,
      ∀ z, ∃ y, (X-L) (Y.l z) = Y.l y := by
  let H := W.flagPart M X
  refine ⟨H-adjoint H,W.tangent_skew M hR (W.flagPart_mem M hX),fun z ↦ ?_⟩
  have hm : H (Y.l z) = X (Y.l z) := by
    rw [show H = _ from rfl,W.flagPart_apply,flagProject_fixed,add_sub_cancel_right]
  rw [sub_apply,sub_apply,hm,sub_sub_cancel]
  exact ⟨_,W.flagPart_adjoint M hR hd X z⟩

end Forms
end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
