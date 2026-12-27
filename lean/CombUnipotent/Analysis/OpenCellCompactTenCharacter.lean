import CombUnipotent.Analysis.OpenCellCompactTenOpposite

/-! # The bare inducing characters of (7.21) and the absolute parameter in (6.5) -/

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)
  (ψ : P →* ℂ)

open RootDensity

/-- Equation (7.21) on the parabolic. Genuineness of the character
in the metaplectic case is treated by the kernel compatibility below. -/
def CharacterPower (s : Kind) : Prop :=
  match s with
  | .B => ∀ p, ψ p ^ 4 = 1
  | .D => ∀ p, ψ p ^ 2 = 1
  | .C | .M => ∀ p, ψ p = 1
  | .Cstar => ∀ p, ψ p ^ 2 = (E.complexBlock (W.block M hj R p)).det
  | .Dstar => ∀ p, ψ p ^ 2 = (E.complexBlock (W.opposite M hj R p)).det

def parameter : Kind → ℝ
  | .Cstar => 1/2
  | .Dstar => -(1/2)
  | _ => 0

theorem parameter_abs (s : Kind) : 2*|parameter s| = s.mult - 1 := by
  cases s <;> norm_num [parameter,Kind.mult]

theorem parameter_gap {s a : Kind} (ha : a = s.dual) (κ : ℕ) (β : ℝ) :
    2*|parameter s| - κ - a.mult < β ↔ -(κ : ℝ) - 1 < β := by
  have he : a.mult = s.mult := by rw [ha]; cases s <;> rfl
  rw [parameter_abs,he]
  constructor <;> intro h <;> linarith

theorem CharacterPower.exponent {s : Kind} (h : W.CharacterPower M hj R E ψ s) :
    W.HasExponent M hj R E ψ (parameter s) := by
  intro p
  cases s <;> simp only [CharacterPower] at h <;> simp only [parameter,Real.rpow_zero]
  · have he := congrArg norm (h p)
    rw [norm_pow,norm_one,show 4 = 2*2 from rfl,pow_mul] at he
    nlinarith [norm_nonneg (ψ p),sq_nonneg (‖ψ p‖^2-1)]
  · rw [h,norm_one]
  · have he := congrArg norm (h p)
    rw [norm_pow,norm_one] at he
    nlinarith [norm_nonneg (ψ p)]
  · rw [h,norm_one]
  · rw [← Real.sqrt_eq_rpow,← h,norm_pow,Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.rpow_neg (norm_nonneg _),← Real.sqrt_eq_rpow]
    have he := congrArg norm (h p)
    rw [norm_pow,opposite_norm] at he
    rw [← Real.sqrt_inv,← he,Real.sqrt_sq (norm_nonneg _)]

theorem CharacterPower.small {s : Kind} (h : W.CharacterPower M hj R E ψ s) (t : S) :
    ‖ψ (smallLift R t)‖ =
      |(Gram.restriction Y.l (B (η t))).det| ^ (parameter s / 2) := by
  rw [(h.exponent W M hj R E ψ).real_power W M hj R]
  exact congrArg (fun a : ℝ ↦ |a| ^ (parameter s / 2)) (R.small_det t)

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
