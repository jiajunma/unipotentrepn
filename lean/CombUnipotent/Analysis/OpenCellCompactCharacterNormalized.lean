import CombUnipotent.Analysis.OpenCellCompactCharacterPaper

/-! # Normalized induction from the bare complex character -/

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

def reciprocal (ψ : P →* ℂ) : P →* ℂ where
  toFun t := ψ t⁻¹
  map_one' := by simp
  map_mul' x y := by rw [mul_inv_rev,map_mul,mul_comm]

theorem reciprocal_apply (p : P) : reciprocal ψ p = (ψ p)⁻¹ := by
  have h : ψ p * ψ p⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  exact eq_inv_of_mul_eq_one_right h

def deltaHalf : P →* ℂ where
  toFun p := (↑(|(planeEnd Y T p).det| ^ ((W.planeDatum M hj).exponent / 2)) : ℂ)
  map_one' := by
    have h : planeEnd Y T (1:P) = (LinearMap.id : U × Z →ₗ[ℝ] U × Z) :=
      congrArg ContinuousLinearMap.toLinearMap (map_one (Extension.planeAction R))
    rw [h,LinearMap.det_id,abs_one,Real.one_rpow,Complex.ofReal_one]
  map_mul' p q := by
    have h : planeEnd Y T (p*q:P) = (planeEnd Y T p).comp (planeEnd Y T q) :=
      congrArg ContinuousLinearMap.toLinearMap (map_mul (Extension.planeAction R) p q)
    rw [h,LinearMap.det_comp,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      Complex.ofReal_mul]

def induce : P →* ℂ := W.deltaHalf M hj R * ψ

include E in
theorem induce_apply (p : P) :
    W.induce M hj R ψ p = (↑(Real.sqrt (W.modulus M hj R p)) : ℂ) * ψ p := by
  rw [W.modulus_eq M hj R E.central,Real.sqrt_eq_rpow,← Real.rpow_mul (abs_nonneg _),
    ← div_eq_mul_one_div]
  rfl

include E in
theorem induce_product (p : P) :
    W.induce M hj R ψ p * W.induce M hj R (reciprocal ψ) p = (W.modulus M hj R p : ℂ) := by
  rw [W.induce_apply M hj R E,W.induce_apply M hj R E,mul_mul_mul_comm,← Complex.ofReal_mul,
    Real.mul_self_sqrt (show 0 ≤ W.modulus M hj R p from abs_nonneg _)]
  change _ * (ψ p * ψ p⁻¹) = _
  rw [← map_mul,mul_inv_cancel,map_one,mul_one]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
