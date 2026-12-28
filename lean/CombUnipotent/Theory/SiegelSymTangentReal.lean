import CombUnipotent.Theory.SiegelSymTangentBlocks

/-! # Lifting the symplectic root directions to the target group -/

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
variable {D : Picture B n} (E : Adapted D) (s₀ : Standard E.toFrame) (a : R.CoverData)

def realize (i : Fin n) (c : ℂ) : E.Blocks i c where
  path := GoodDirections.axis a
    (s₀.lie ((-root i c)) (by rw [Matrix.transpose_neg,transpose_root])
      (by rw [Matrix.conjTranspose_neg,Matrix.transpose_neg,sym_adjoint]))
  direction := GoodDirections.direction a _
  up w r := by
    have he := s₀.above ((-root i c)) w
    rw [Matrix.neg_mulVec] at he
    rw [← neg_neg (root i c *ᵥ E.bottom w),← he,Pi.neg_apply]
    exact SiegelBlock.inverse_entry a _ ((LinearMap.proj r).comp E.top) w
  down w r := by
    have he := s₀.below ((-root i c)) w
    rw [Matrix.conjTranspose_neg,adjoint_root,
      Matrix.neg_mulVec] at he
    rw [← neg_neg (root i (conj c) *ᵥ E.top w),← he,Pi.neg_apply]
    exact SiegelBlock.inverse_entry a _ ((LinearMap.proj r).comp E.bottom) w

end Adapted

end BMSZ.Theory.SiegelSymGeometry
