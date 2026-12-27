import CombUnipotent.Analysis.OpenCellCompactCharacterTarget

/-! # A Witt frame on the target and its three weights -/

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
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
variable (R : Diagonal Y P T a b)

def firstTwo (Y : Gram.Witt Q A B Z) : U × Z →ₗ[ℝ] D :=
  Y.j.toLinearMap.coprod Y.l.toLinearMap

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem firstTwo_apply (Y : Gram.Witt Q A B Z) (x : U × Z) :
    firstTwo Y x = Y.j x.1 + Y.l x.2 := rfl

omit [FiniteDimensional ℝ Z] in
theorem firstTwo_injective (Y : Gram.Witt Q A B Z) : Function.Injective (firstTwo Y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [firstTwo_apply] at hx
  have h := congrArg (ContinuousLinearMap.adjoint Y.j.toContinuousLinearMap) hx
  rw [map_add,Gram.left_inverse,Gram.adjoint_zero Y.j (Y.orth x.2),add_zero,map_zero] at h
  rw [h,map_zero,zero_add] at hx
  exact Prod.ext h (Y.l.injective (hx.trans (map_zero _).symm))

include hd in
omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem firstTwo_radical (z : Z) (x : U × Z) :
    M.form (firstTwo Y (0,z)) (firstTwo Y x) = 0 := by
  rw [← hd,firstTwo_apply,firstTwo_apply,W.split]
  have h := W.split 0 x.1 0 0
  rw [map_zero,map_zero,zero_add,add_zero,W.zero] at h
  exact h.symm

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem firstTwo_ops (i : I) (x : U × Z) :
    firstTwo Y (W.a i x.1,W.c i x.2) = W.b i (firstTwo Y x) := by
  rw [firstTwo_apply,firstTwo_apply,map_add,W.middle,W.iso]

def targetFrame : ((U × Z) × Z) ≃ₗ[ℝ] D :=
  M.basis (firstTwo_injective Y) hs (W.firstTwo_radical M hd)

theorem frame_apply (x : (U × Z) × Z) :
    W.targetFrame M hd hs x = Y.j x.1.1 + Y.l x.1.2 + M.dual (firstTwo_injective Y) x.2 :=
  rfl

theorem frame_form (x y : (U × Z) × Z) :
    W.d (W.targetFrame M hd hs x) (W.targetFrame M hd hs y) =
      (W.u x.1.1 y.1.1 + ⟪y.2,x.1.2⟫_ℝ) + M.sign * ⟪x.2,y.1.2⟫_ℝ := by
  rw [hd]
  change M.form (M.complete (firstTwo_injective Y) x) (M.complete _ y) = _
  rw [M.formula _ (W.firstTwo_radical M hd),← hd,firstTwo_apply,firstTwo_apply,W.split]

theorem frame_ops (i : I) (x : (U × Z) × Z) :
    W.targetFrame M hd hs ((W.a i x.1.1,W.c i x.1.2),M.opposite W.c i x.2) =
      W.b i (W.targetFrame M hd hs x) :=
  M.complete_commute (firstTwo_injective Y) W.firstTwo_ops i x

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
