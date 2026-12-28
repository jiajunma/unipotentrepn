import CombUnipotent.Theory.GoodIntegralOscillatorSmallDRotation
import CombUnipotent.Theory.SiegelLengthNormalized

/-! # The split one-parameter subgroup on the specified symplectic target -/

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

abbrev plane := P.factors.chart.frame.native

def axis (t : ℝ) : P.R.G := lifted ((nativeFrame (plane P)).dilate (t/2))

theorem axis_rep (t : ℝ) : rep P.R (axis P t) = (nativeFrame (plane P)).dilate t := by
  rw [axis,over,Frame.dilate_mul,add_halves]

include hd in
theorem direction : Direction (axis P) := by
  let D := nativeFrame (plane P)
  have H := (P.family.phase P.factors.k).large
  have a : Function.Injective (rep P.R) :=
    H.standard.faithful (by rw [ambient P hd]; decide)
  refine ⟨(path H D.dilate_cont).comp
    (continuous_id.div_const (2:ℝ)),a ?_,fun t r ↦ a ?_⟩
  · rw [axis_rep,Frame.dilate_zero,map_one]
  rw [axis_rep,map_mul,axis_rep,axis_rep,Frame.dilate_mul]

include hd hk

theorem dimension : finrank ℂ (nativeFrame (plane P)).X = 1 :=
  (nativeFrame (plane P)).grade.finrank_eq.trans (rank P hd hk)

theorem determinant_on_line (p : (plane P).large) {α : ℂ}
    (he : ∀ x ∈ (plane P).X, (rep P.R p.val).val x = α • x) :
    SiegelCharacter.determinant (plane P) p = α := by
  rw [← SiegelDistribution.block_det]
  have h : (nativeFrame (plane P)).block (keeps (plane P) p) =
      α • (LinearMap.id : End ℂ (nativeFrame (plane P)).X) :=
    LinearMap.ext fun x ↦ Subtype.ext (he x.val x.prop)
  rw [h,LinearMap.det_smul,LinearMap.det_id,dimension P hd hk,pow_one,mul_one]

theorem determinant_on_compact (p : (plane P).large) (hp : p.val ∈ P.R.native.K) :
    SiegelCharacter.determinant (plane P) p = character P hd hk ⟨p.val,hp⟩ :=
  ((SiegelDistribution.block_det _ p).symm.trans
    ((nativeFrame (plane P)).det (keeps (plane P) p) hp).symm)

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
