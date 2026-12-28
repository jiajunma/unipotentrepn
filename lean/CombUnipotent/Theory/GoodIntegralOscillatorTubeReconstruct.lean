import CombUnipotent.Theory.GoodIntegralOscillatorTubeProjection

/-! # Expansion in the positive basis and its quaternionic image -/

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


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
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

namespace GradeBasis
variable (e : GradeBasis R n)

def combine (a b : Vec n) : R.V := ∑ i, (a i • R.space.J (e.e i) + b i • e.e i)

theorem upper_combine (a b : Vec n) : e.upper (e.combine a b) = a := by
  funext j
  simp [combine,Finset.sum_apply,e.upper_J,e.upper_e]

theorem lower_combine (a b : Vec n) : e.lower (e.combine a b) = b := by
  funext j
  simp [combine,Finset.sum_apply,e.lower_J,e.lower_e]

theorem onto : Function.Surjective (e.upper.prod e.lower) :=
  fun z ↦ ⟨e.combine z.1 z.2,Prod.ext (e.upper_combine _ _) (e.lower_combine _ _)⟩

include e in
theorem size : finrank ℂ R.V = finrank ℂ (Vec n × Vec n) := by
  have he : finrank ℂ (Vec n) = 2*n := by simp [Vec,Skew.Point,Nat.mul_comm]
  rw [← R.space.gradingSignature_sum,← R.space.gradingSignature_eq_of_d_neg e.grade,
    e.dim,Module.finrank_prod,he]

theorem injective : Function.Injective (e.upper.prod e.lower) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (e.size)).mpr e.onto

theorem reconstruct (v : R.V) : e.combine (e.upper v) (e.lower v) = v :=
  e.injective (Prod.ext (e.upper_combine _ _) (e.lower_combine _ _))

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
