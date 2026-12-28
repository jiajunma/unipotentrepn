import CombUnipotent.Theory.SiegelSymUnitaryDeterminant

/-! # Coordinate functions are continuous and right-finite -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

open Tube (FiniteFunction)

namespace GradeBasis
variable (e : GradeBasis R n)
variable (u : F.Coordinates k)

theorem entries (T : R.V →ₗ[ℂ] Vec n) (i j : Fin n) :
    FiniteFunction (fun x : R.native.K ↦ (e.frame u).block T x.val i j) := by
  simp only [SiegelGraph.Frame.entry]
  exact Tube.GradeBasis.coefficient ((LinearMap.proj i).comp T) _

theorem bottom_finite (i j : Fin n) :
    FiniteFunction (fun x ↦ (e.bottom u x)⁻¹ i j) := by
  have he (x : R.native.K) : (e.bottom u x).det = (Quat.det R x)⁻¹ := e.character u x
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,he,inv_inv,Matrix.smul_apply,smul_eq_mul]
  exact (FiniteFunction.character _ (Quat.continuous R)).mul
    (FiniteFunction.adjugate (M := e.bottom u) (e.entries u e.lower) i j)

theorem graph_finite (i j : Fin n) :
    FiniteFunction (fun x ↦ e.Z u x i j) := by
  simp only [Z,Matrix.mul_apply]
  exact FiniteFunction.sum _ _ fun t ↦ (e.entries u e.upper i t).mul (e.bottom_finite u t j)

end GradeBasis

end BMSZ.Theory.SiegelSymGeometry
