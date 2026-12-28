import CombUnipotent.Theory.GoodIntegralOscillatorTubeOff

/-! # The two prescribed skew paths from the real Lie algebra -/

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
variable {E : SiegelGraph.Frame u (Point (Fin n))}

namespace Standard
variable (h : Standard E)

open Picture

theorem transpose_root (i : Fin n) (c : ℂ) : (root i c)ᵀ = -root i c := by
  simp only [root,Matrix.transpose_sub,Matrix.transpose_single,neg_sub]

theorem adjoint_root (i : Fin n) (c : ℂ) : (root i (conj c))ᴴ = -root i c := by
  simp only [root,Matrix.conjTranspose_sub,Matrix.conjTranspose_single,neg_sub,
    Complex.star_def,starRingEnd_self_apply]

theorem skew_adjoint (i : Fin n) (c : ℂ) :
    ((root i (conj c))ᴴ)ᵀ = -(root i (conj c))ᴴ := by
  rw [adjoint_root,Matrix.transpose_neg,transpose_root]

end Standard

namespace Picture.Adapted
open Tube.Standard
variable {D : Picture B n} (H : D.Adapted) (s₀ : Standard H.toFrame) (a : R.CoverData)

def realize (i : Fin n) (c : ℂ) : H.Blocks i c where
  path := GoodDirections.axis a
    (s₀.lie (root i (conj c)) (transpose_root _ _) (skew_adjoint _ _))
  direction := GoodDirections.direction a _
  up w r := by
    rw [Matrix.neg_mulVec,Pi.neg_apply,← s₀.above]
    exact SiegelBlock.inverse_entry a _ ((LinearMap.proj r).comp H.top) w
  down w r := by
    have he := s₀.below (root i (conj c)) w
    rw [adjoint_root,Matrix.neg_mulVec] at he
    rw [← neg_neg (root i c *ᵥ H.top w),← he,Pi.neg_apply]
    exact SiegelBlock.inverse_entry a _ ((LinearMap.proj r).comp H.bottom) w

end Picture.Adapted
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
