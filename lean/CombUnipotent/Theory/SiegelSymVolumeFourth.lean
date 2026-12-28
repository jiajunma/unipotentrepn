import CombUnipotent.Theory.SiegelSymVolumeLine

/-! # A branch-independent amplitude identity -/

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


namespace Adapted
variable {D : Picture B n} (E : Adapted D)
variable {x y : R.native.K} {g : R.G} {p : u.frame.native.large}
  (he : x.val * g = p.val * y.val)

def det (b : Bool) (x : R.native.K) (g : R.G) :=
  Tube.star b (E.move E.bottom x g).det

theorem det_one (b : Bool) (x : R.native.K) : E.det b x 1 = 1 := by
  rw [det,E.lower,Matrix.det_one]
  cases b <;> simp [Tube.star]

include he in
theorem radial (b : Bool) (hs : Setup s xs q) (hr : s = .B ∨ s = .D)
    (hψ : u.frame.native.Natural ψ) :
    (u.frame.native.char ψ p)^4 * (E.det b x g * conj (E.det b x g))^xs.sum = 1 := by
  have ht : ‖E.det b x g‖ = ‖(E.move E.bottom x g).det‖ := by
    cases b <;> simp [det,Tube.star]
  rw [scalar hs hr hψ,Complex.mul_conj,Complex.normSq_eq_norm_sq,ht,Complex.ofReal_pow,
    ← mul_pow,← mul_pow,mul_comm,← Complex.ofReal_mul,E.reciprocal he,Complex.ofReal_one,
    one_pow,one_pow]

include he in
theorem angular (b : Bool) (a : ℤ) {α : ℕ} (hδ : D.δ = delta R)
    (h : ∀ x, D.twist x ^ 4 = D.δ x ^ α) :
    line D b a y ^ 4 / line D b a x ^ 4 =
      (conj (E.det b x g) / E.det b x g) ^ exponent α b a := by
  have hp : Tube.star b (D.δ y) = Tube.star b (D.δ x) *
      (conj (E.det b x g) / E.det b x g) := by
    cases b <;> simp [det,Tube.star,hδ,E.phase he]
  rw [line_power _ _ _ _ hδ h,line_power _ _ _ _ hδ h,hp,mul_zpow,
    mul_div_cancel_left₀ _ (zpow_ne_zero _ (oriented_ne D b x))]

theorem identity (b : Bool) (a : ℤ) (x : R.native.K) (g : R.G)
    (hs : Setup s xs q) (hr : s = .B ∨ s = .D)
    (hψ : u.frame.native.Natural ψ) {α : ℕ} (hδ : D.δ = delta R)
    (h : ∀ x, D.twist x ^ 4 = D.δ x ^ α) :
    amplitude D b a x g ^ 4 * (E.det b x g * conj (E.det b x g))^xs.sum =
      (conj (E.det b x g) / E.det b x g) ^ exponent α b a := by
  obtain ⟨p,y,he,_,hv⟩ := E.evaluate x g
  rw [amplitude,hv,vacuum_eval,div_pow,mul_pow,mul_div_assoc,E.angular he b a hδ h,
    mul_right_comm,E.radial he b hs hr hψ,one_mul]

end Adapted

end BMSZ.Theory.SiegelSymGeometry
