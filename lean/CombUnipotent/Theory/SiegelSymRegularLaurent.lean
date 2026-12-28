import CombUnipotent.Theory.SiegelSymRegularAlgebra

/-! # Adjoining the inverse of the determinant character -/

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
open Skew.Compact (column)
open Matrix (fromBlocks)
open Analysis.OpenCell.Compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

variable (H : D.Data)
include H

theorem det_polynomial : ⇑D.δ ∈ D.algebra := by
  have he : ⇑D.δ = (fun _ ↦ (D.coords 1).det⁻¹) * (fun x ↦ (D.coords x).det) := by
    funext x
    rw [Pi.mul_apply,H.det x,← mul_assoc,inv_mul_cancel₀ (D.det_ne H _),one_mul]
  rw [he]
  exact D.algebra.mul_mem (D.constant _) (D.polynomial_det D.entries_polynomial)

def regular (H : D.Data) : Subalgebra ℂ (R.native.K → ℂ) :=
  Tube.Laurent.algebra D.algebra (D.det_polynomial H)

theorem polynomial_regular : D.algebra ≤ D.regular H := Tube.Laurent.base _ _

theorem power_regular (d : ℤ) : (fun x ↦ D.δ x ^ d) ∈ D.regular H :=
  Tube.Laurent.powers _ _ (monoid_ne _) d

theorem graph_adjugate (x : R.native.K) :
    (D.coords x).adjugate = (D.coords x).det • (D.coords x)ᴴ := by
  have hu : (D.coords x)ᴴ * D.coords x = 1 := Matrix.mem_unitaryGroup_iff'.mp (H.unitary x)
  calc
    _ = (D.coords x)ᴴ * D.coords x * (D.coords x).adjugate := by rw [hu,one_mul]
    _ = _ := by rw [mul_assoc,Matrix.mul_adjugate,mul_smul_comm,mul_one]

theorem conjugate_entry (i j : Fin n) :
    (fun x ↦ conj (D.coords x i j)) ∈ D.regular H := by
  refine ⟨1,?_⟩
  have he : (⇑D.δ) ^ (1 : ℕ) * (fun x ↦ conj (D.coords x i j)) =
      (fun _ ↦ (D.coords 1).det⁻¹) * (fun x ↦ (D.coords x).adjugate j i) := by
    funext x
    rw [pow_one,Pi.mul_apply,Pi.mul_apply,D.graph_adjugate H,Matrix.smul_apply,
      Matrix.conjTranspose_apply,Complex.star_def,smul_eq_mul,H.det x,mul_assoc,← mul_assoc,
      inv_mul_cancel₀ (D.det_ne H _),one_mul]
  rw [he]
  exact D.algebra.mul_mem (D.constant _) (D.polynomial_adjugate j i)

end Picture

end BMSZ.Theory.SiegelSymSpectrum
