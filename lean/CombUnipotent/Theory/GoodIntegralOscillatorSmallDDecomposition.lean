import CombUnipotent.Theory.GoodIntegralOscillatorSmallDTorus
import CombUnipotent.Theory.GoodIntegralOscillatorSmallDScalar
import CombUnipotent.Theory.GoodIntegralOscillatorSmallDNorm

/-! # Both scalar characters on the real rotated dilation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace SmallD

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable (P : SiegelProblem) (hd : P.s = .D) (hk : P.xs.sum = 2)

variable (j : Characters P.s)

include hd hk

theorem unit (a : P.R.native.K) :
    conj (character P hd hk a) * character P hd hk a = 1 := by
  rw [Complex.conj_mul',unitary P hd hk,Complex.ofReal_one,one_pow]

theorem decompose (a : P.R.native.K) (t : ℝ) :
    ∃ p : (plane P).large, ∃ b : P.R.native.K,
      a.val * axis P t = p.val * b.val ∧
      (plane P).char (P.factors.ψ j) p = (radial (character P hd hk a) t)⁻¹ ∧
      character P hd hk b = Circle.turn (character P hd hk a) t := by
  let z := character P hd hk a
  obtain ⟨b,hb⟩ := onto P hd hk (Circle.unit (unit P hd hk a) t)
  have h : ∀ x ∈ (plane P).X, (rep P.R (a.val * axis P t * b.val⁻¹)).val x =
      (radial z t)⁻¹ • x := by
    intro x hx
    rw [map_mul,map_mul,map_inv,axis_rep]
    exact block (nativeFrame (plane P)) (grade P hd) (symplectic P hd)
      (acts P hd hk a) (unit P hd hk a) t (hb ▸ acts P hd hk b) hx
  let p : (plane P).large :=
    ⟨a.val * axis P t * b.val⁻¹,((plane P).parabolic _).mpr fun x hx ↦ by
      change (rep P.R _).val x ∈ _
      rw [h x hx]
      exact Submodule.smul_mem _ _ hx⟩
  refine ⟨p,b,(inv_mul_cancel_right _ _).symm,?_,hb⟩
  rw [scalar_value P hd hk,determinant_on_line P hd hk p h]
  split
  · simp only [radial,norm_inv,Complex.norm_of_nonneg (norm_nonneg _),Complex.ofReal_inv,z]
  rfl

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
