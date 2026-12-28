import CombUnipotent.Theory.SiegelSymVolumeScalar

/-! # Evaluating genuine and ordinary translated sections -/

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

theorem evaluate (x : R.native.K) (g : R.G) :
    ∃ (p : u.frame.native.large) (y : R.native.K), x.val * g = p.val * y.val ∧
      E.move E.top x g * (E.move E.bottom x g)⁻¹ = D.coords y ∧
      ∀ v, B.compact (L.τ g v) x = u.frame.native.char ψ p * B.compact v y := by
  obtain ⟨p,y,he⟩ := u.frame.native.decompose (x.val * g)
  change x.val * g = p.val * y.val at he
  refine ⟨p,y,he,?_,fun v ↦ ?_⟩
  · rw [E.ratio he,mul_assoc,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (E.nonzero he)),mul_one]
  rw [← B.formula v p y,← B.translate]
  change B.compact (L.τ x.val (L.τ g v)) 1 = B.compact (L.τ (p.val * y.val) v) 1
  rw [← he,map_mul]
  rfl

end Adapted

variable (D : Picture B n) (b : Bool) (a : ℤ) (x : R.native.K)

def line := D.twist x * Tube.star b (D.δ x) ^ (-a)

theorem line_ne : line D b a x ≠ 0 := D.factor_ne b a x

theorem vacuum_eval : B.compact (D.embed b a 1) x = line D b a x := by
  rw [D.evaluate,map_one,mul_one]
  rfl

def amplitude (g : R.G) :=
  B.compact (L.τ g (D.embed b a 1)) x / line D b a x

theorem amplitude_one : amplitude D b a x 1 = 1 := by
  rw [amplitude,map_one]
  change B.compact (D.embed b a 1) x / _ = _
  rw [vacuum_eval,div_self (line_ne _ _ _ _)]

theorem factor {g : R.G} {p : u.frame.native.large} {y : R.native.K}
    (he : ∀ v, B.compact (L.τ g v) x = u.frame.native.char ψ p * B.compact v y) :
    ∀ f, B.compact (L.τ g (D.embed b a f)) x =
      line D b a x * (amplitude D b a x g * MvPolynomial.eval (D.point b y) f) := by
  intro f
  rw [amplitude,he,he,vacuum_eval,D.evaluate,← mul_assoc,← mul_assoc (line D b a x),
    mul_div_cancel₀ _ (line_ne _ _ _ _)]
  rfl

end BMSZ.Theory.SiegelSymGeometry
