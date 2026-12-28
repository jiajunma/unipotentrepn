import CombUnipotent.Theory.SiegelSymTangentAdapted

/-! # The diagonal root and its trace -/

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


def root (i : Fin n) (c : ℂ) : MatrixSpace n :=
  Matrix.single i i c

theorem transpose_root (i : Fin n) (c : ℂ) : (root i c)ᵀ = root i c :=
  Matrix.transpose_single _ _ _

theorem adjoint_root (i : Fin n) (c : ℂ) : (root i c)ᴴ = root i (conj c) := by
  rw [root,root,Matrix.conjTranspose_single,Complex.star_def]

theorem sym_adjoint (i : Fin n) (c : ℂ) :
    ((root i c)ᴴ)ᵀ = (root i c)ᴴ := by
  rw [adjoint_root,transpose_root]

variable (D : Picture B n) (x : R.native.K) (i : Fin n) (c : ℂ)

theorem trace_root : (root i c * D.coords x).trace = c * D.Z x (i,i) := by
  simp only [root,Matrix.trace_single_mul,smul_eq_mul,Picture.coords,Matrix.of_apply]

theorem sandwich (r t : Fin n) :
    (D.coords x * (root i c * D.coords x)) r t = D.Z x (r,i) * (c * D.Z x (i,t)) := by
  simp [root,Picture.coords,Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul,
    Finset.sum_ite_irrel]

end BMSZ.Theory.SiegelSymGeometry
