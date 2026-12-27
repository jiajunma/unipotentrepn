import CombUnipotent.Analysis.OpenCellCompactCharacterExponent

/-! # The plane determinant in arbitrary and orthonormal coordinates -/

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

omit [FiniteDimensional ℝ U] in
theorem planeInjective (Y : Gram.Witt Q A B Z) : Function.Injective (hilbertPlane Y) := by
  intro x y he
  have h : planeMap Y x = planeMap Y y := congrArg WithLp.ofLp he
  exact (Extension.plane_retract Y _).symm.trans ((congrArg (planeProject Y) h).trans
    (Extension.plane_retract Y _))

theorem restriction_det (p : P) : (restriction R p).det = (planeEnd Y T p).det := by
  let e := LinearEquiv.ofInjective (hilbertPlane Y) (planeInjective Y)
  have he : (restriction R p).toLinearMap =
      e.toLinearMap.comp ((planeEnd Y T p).comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    change restriction R p (e y) = e (planeEnd Y T p (e.symm (e y)))
    rw [e.symm_apply_apply]
    exact Subtype.ext (congrArg (WithLp.toLp 2) (Extension.plane_realize R p y))
  exact (congrArg LinearMap.det he).trans (LinearMap.det_conj _ e)

theorem modulus_eq (hc : (W.planeDatum M hj).Central) (p : P) :
    W.modulus M hj R p = |(planeEnd Y T p).det| ^ (W.planeDatum M hj).exponent := by
  rw [modulus,Siegel.Datum.det_rpow _ hc,← restriction_det R]
  rfl

theorem normalized_powers {c₁ c₂ : P →* ℂ} {d₁ d₂ : ℝ}
    (hc : (W.planeDatum M hj).Central)
    (hs : d₁ + d₂ = (W.planeDatum M hj).exponent)
    (hm₁ : ∀ p : P, ‖c₁ p‖ = |(planeEnd Y T p).det| ^ d₁)
    (hm₂ : ∀ p : P, ‖c₂ p‖ = |(planeEnd Y T p).det| ^ d₂)
    (hp : ∀ p, c₁ p * c₂ p = (‖c₁ p * c₂ p‖ : ℂ))
    (p : P) : c₁ p * c₂ p = (W.modulus M hj R p : ℂ) := by
  rw [hp,norm_mul,hm₁,hm₂,W.modulus_eq M hj R hc,← hs,Real.rpow_add (abs_pos.mpr (R.det_ne p))]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
