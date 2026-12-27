import CombUnipotent.Analysis.OpenCellCompactRadicalBasis

/-! # The split torus acting on the small isotropic summand -/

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

def dilate (U Z : Type*) [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : ℝ} (ht : t ≠ 0) : ((U × Z) × Z) ≃ₗ[ℝ] ((U × Z) × Z) :=
  ((LinearEquiv.refl ℝ U).prodCongr (LinearEquiv.smulOfNeZero ℝ Z _ ht)).prodCongr
    (LinearEquiv.smulOfNeZero ℝ Z _ (inv_ne_zero ht))

def torus {t : ℝ} (ht : t ≠ 0) : D ≃ₗ[ℝ] D :=
  let F := W.targetFrame M hd hs
  F.symm.trans ((dilate U Z ht).trans F)

variable {t : ℝ} (ht : t ≠ 0)
theorem torus_apply (x : (U × Z) × Z) :
    W.torus M hd hs ht (W.targetFrame M hd hs x) =
      W.targetFrame M hd hs ((x.1.1,t • x.1.2),t⁻¹ • x.2) := by
  change W.targetFrame M hd hs
    (dilate U Z ht ((W.targetFrame M hd hs).symm (W.targetFrame M hd hs x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem torus_preserve (x y : D) :
    W.d (W.torus M hd hs ht x) (W.torus M hd hs ht y) = W.d x y := by
  obtain ⟨x,rfl⟩ := (W.targetFrame M hd hs).surjective x
  obtain ⟨y,rfl⟩ := (W.targetFrame M hd hs).surjective y
  rw [W.torus_apply,W.torus_apply,W.frame_form,W.frame_form]
  simp only [real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ ht]

theorem torus_ops (i : I) (x : D) :
    W.torus M hd hs ht (W.b i x) = W.b i (W.torus M hd hs ht x) := by
  obtain ⟨x,rfl⟩ := (W.targetFrame M hd hs).surjective x
  rw [← W.frame_ops,W.torus_apply,W.torus_apply,← W.frame_ops]
  simp only [map_smul]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
