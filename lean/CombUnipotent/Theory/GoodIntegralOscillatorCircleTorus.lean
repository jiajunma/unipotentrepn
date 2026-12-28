import CombUnipotent.Theory.GoodIntegralOscillatorCircleBlock

/-! # A genuine split direction and compact rotations of the specified real group -/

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

namespace Circle

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)
  (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (hψ : u.frame.native.Natural ψ)

def axis (u : F.Coordinates k) (hc : s = .Cstar) (t : ℝ) : R.G :=
  lifted ((SiegelFourier.frame u.frame.native hc).dilate (t/2))

theorem axis_rep (t : ℝ) :
    rep R (axis u hc t) = (SiegelFourier.frame u.frame.native hc).dilate t := by
  rw [axis,over,Frame.dilate_mul,add_halves]

theorem direction : Direction (axis u hc) := by
  let D := SiegelFourier.frame u.frame.native hc
  have a : Function.Injective (rep R) :=
    (F.phase k).large.standard.faithful (by rw [SiegelRankOne.large hc k F]; decide)
  refine ⟨(path (F.phase k).large D.dilate_cont).comp
    (continuous_id.div_const (2:ℝ)),a ?_,fun t r ↦ a ?_⟩
  · rw [axis_rep,Frame.dilate_zero,map_one]
  rw [axis_rep,map_mul,axis_rep,axis_rep,Frame.dilate_mul]

include F hs hc hk k in
theorem compact {z : ℂ} (hz : conj z * z = 1) :
    ∃ a : R.native.K, Scalar R.space (rep R a.val) z ∧ SiegelRankOne.det R a = z ^ 2 := by
  obtain ⟨b,hb,hs'⟩ := rotation (grading F hc k) hz
  obtain ⟨a,rfl⟩ := R.onto b
  refine ⟨⟨a,hb⟩,hs',?_⟩
  exact (determinant hb hs').trans (congrArg (z ^ ·) (grade_dim F hs hc hk k))

theorem square_root {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ z : ℂ, conj z * z = 1 ∧ z ^ 2 = w := by
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  refine ⟨z,?_,rfl⟩
  rw [Complex.conj_mul',← Complex.ofReal_pow,← norm_pow,hw,Complex.ofReal_one]

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
