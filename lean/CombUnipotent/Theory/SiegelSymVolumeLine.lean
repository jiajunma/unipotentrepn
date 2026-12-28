import CombUnipotent.Theory.SiegelSymVolumeValue

/-! # Fourth power in the two graph orientations -/

noncomputable section

namespace BMSZ.Theory.SiegelSymGeometry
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
open ClassicalGroup.Family.SiegelFactors
open SiegelSymSpectrum
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum
open GradeBasis
open SiegelCharacter (determinant sign)
open SiegelFrobenius (weight)
open SiegelGraph (Tangent)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}


def exponent (α : ℕ) (b : Bool) (a : ℤ) : ℤ :=
  (if b then -(α:ℤ) else (α:ℤ)) + (-a)*4

variable (D : Picture B n) (b : Bool) (a : ℤ) (x : R.native.K)

theorem signed {α : ℕ} (hδ : D.δ = delta R) (h : ∀ x, D.twist x ^ 4 = D.δ x ^ α) :
    D.twist x ^ 4 = Tube.star b (D.δ x) ^ (if b then -(α:ℤ) else (α:ℤ)) := by
  cases b
  · exact (h x).trans (zpow_natCast _ _).symm
  change _ = conj (D.δ x) ^ (-(α:ℤ))
  rw [h,zpow_neg,zpow_natCast,← inv_pow,← Complex.inv_eq_conj,inv_inv]
  rw [hδ,delta_apply,norm_pow,Quat.unitary,one_pow]

theorem oriented_ne : Tube.star b (D.δ x) ≠ 0 := by
  cases b <;> simp [Tube.star,Picture.monoid_ne]

theorem line_power {α : ℕ} (hδ : D.δ = delta R) (h : ∀ x, D.twist x ^ 4 = D.δ x ^ α) :
    line D b a x ^ 4 = Tube.star b (D.δ x) ^ exponent α b a := by
  rw [line,mul_pow,signed D b x hδ h,exponent,zpow_add₀ (oriented_ne D b x),zpow_mul,zpow_ofNat]

end BMSZ.Theory.SiegelSymGeometry
