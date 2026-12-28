import CombUnipotent.Theory.SiegelSymLabelsFaithful

/-! # The determinant shift with its base point scalar -/

noncomputable section

namespace BMSZ.Theory.SiegelSymSpectrum
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Skew.Compact (Adjacent liftWeight)
open ClassicalGroup.Family.SiegelFactors
open Tube (star)
open Fischer.Motion
open scoped Matrix
open Tube (generated contains generated_le stable_generated finite_generated)
open Skew (Entries row)
open MvPolynomial
open SiegelJacobi (entry minor minor_ne)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

variable (H : D.Data)
include H

theorem det_ne (x : R.native.K) : (D.coords x).det ≠ 0 := by
  have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp (H.unitary x))
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact left_ne_zero_of_mul (h.trans_ne one_ne_zero)

theorem shift (b : Bool) (a : ℤ) (p : Polynomials n) :
    D.embed b (a+1) (minor n n * p) =
      star b (D.coords 1).det • D.embed b a p := by
  apply B.inj
  apply ContinuousMap.ext
  intro x
  have hv : eval (D.point b x) (minor n n) =
      star b (D.coords 1).det * star b (D.δ x) := by
    rw [D.at_minor b x n le_rfl]
    change (D.orientation b x).det = _
    cases b
    · exact H.det x
    rw [orientation_true,Matrix.det_conjTranspose,H.det]
    exact map_mul (starRingEnd ℂ) _ _
  have hn : star b (D.δ x) ≠ 0 := by cases b <;> simp [Tube.star,monoid_ne]
  rw [D.evaluate,map_smul,smul_apply,smul_eq_mul,D.evaluate,map_mul]
  change D.twist x * _ * (eval (D.point b x) (minor n n) * _) = _
  rw [hv,neg_add_rev,zpow_add₀ hn,zpow_neg_one]
  field_simp

end Picture

end BMSZ.Theory.SiegelSymSpectrum
