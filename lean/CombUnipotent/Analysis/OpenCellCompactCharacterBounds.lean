import CombUnipotent.Analysis.OpenCellCompactCharacterNormalized

/-! # The two absolute value powers from the one input (6.5) -/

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
open ContinuousLinearMap
variable (R : Diagonal Y P T a b)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)
  (ψ : P →* ℂ)

def HasExponent (ν : ℝ) : Prop :=
  ∀ p : P, ‖ψ p‖ = ‖(E.complexBlock (W.block M hj R p)).det‖ ^ ν

variable {E ψ} {ν : ℝ}

theorem HasExponent.real_power (h : W.HasExponent M hj R E ψ ν) (p : P) :
    ‖ψ p‖ = |(planeEnd Y T p).det| ^ (ν/2) := by
  rw [h,E.det_power,← restriction_det R]
  rfl

theorem HasExponent.reciprocal (h : W.HasExponent M hj R E ψ ν) :
    W.HasExponent M hj R E (reciprocal ψ) (-ν) := by
  intro p
  rw [reciprocal_apply,norm_inv,h,Real.rpow_neg (norm_nonneg _)]

theorem HasExponent.induced (h : W.HasExponent M hj R E ψ ν) (p : P) :
    ‖W.induce M hj R ψ p‖ = |(planeEnd Y T p).det| ^
      ((W.planeDatum M hj).exponent / 2 + ν/2) := by
  change ‖(↑(|(planeEnd Y T p).det| ^ ((W.planeDatum M hj).exponent / 2)) : ℂ) * ψ p‖ = _
  rw [Real.rpow_add (abs_pos.mpr (R.det_ne p)),norm_mul,
    Complex.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),h.real_power W M hj R]

theorem induce_continuous [TopologicalSpace J] (ht : Continuous T)
    (h : Continuous ψ) : Continuous (W.induce M hj R ψ) := by
  have hl : Continuous (fun p : P ↦ (planeEnd Y T p).det) :=
    continuous_det.comp ((Extension.planeBlock Y).continuous.comp
      (ht.comp continuous_subtypeVal))
  have hd : Continuous (W.deltaHalf M hj R) := Complex.continuous_ofReal.comp
    (hl.abs.rpow_const (p := (W.planeDatum M hj).exponent / 2)
      (fun p ↦ Or.inl (abs_ne_zero.mpr (R.det_ne p))))
  exact hd.mul h

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
