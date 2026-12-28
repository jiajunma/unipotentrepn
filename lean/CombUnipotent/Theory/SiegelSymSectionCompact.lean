import CombUnipotent.Theory.SiegelSymSectionEmbed

/-! # Verification of the compact picture from the geometric frame -/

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
open Fischer
open Tube (FiniteFunction star)
open SiegelSymmetric (Slot)
open MvPolynomial

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace GradeBasis
variable (e : GradeBasis R n)
variable (B : ScalarSection u ψ L) (T : Twist u ψ)

theorem coordinates_matrix (k : R.native.K) :
    (e.picture B T).coords k = e.Z u k := Matrix.ext fun _ _ ↦ rfl

theorem data : (e.picture B T).Data := by
  constructor
  · intro M hM
    obtain ⟨a,ha⟩ := e.congruences u M hM
    exact ⟨a,fun x ↦ by rw [e.coordinates_matrix,e.coordinates_matrix,ha]⟩
  · intro a
    exact ⟨_,e.rotation_unitary u a,fun x ↦ by
      rw [e.coordinates_matrix,e.coordinates_matrix,e.rotated]⟩
  · intro x
    rw [e.coordinates_matrix]
    exact e.unitary u x
  · intro x
    rw [e.coordinates_matrix,e.coordinates_matrix]
    exact e.determinant u x
  intro b a p
  apply Tube.finite_generated (B := B)
  have he : ⇑(B.compact ((e.picture B T).embed b a p)) = e.value T b a p :=
    funext ((e.picture B T).evaluate b a p)
  rw [he]
  exact (e.finite T b a p).finite

theorem fibre : (e.picture B T).Stabilizer := by
  intro y hy
  rw [e.coordinates_matrix,e.coordinates_matrix] at hy
  exact (e.stabilizer u y).mp hy

def types : (e.picture B T).Types :=
  (e.picture B T).types (e.data B T) ((e.picture B T).exhaustive (e.data B T) (e.fibre B T))

def compact {d : ℕ} (h : (e.picture B T).Boosts d) : CompactModel B n d :=
  (e.picture B T).compact (e.data B T) (e.fibre B T) h

end GradeBasis

end BMSZ.Theory.SiegelSymGeometry
