import CombUnipotent.Theory.SiegelSymRegularFinite

/-! # A regular function detecting the fibre at the identity -/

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
open Tube (FiniteFunction)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

def discrepancy (x : R.native.K) (j : Slot (Fin n)) :=
  D.coords x j.1 j.2 - D.coords 1 j.1 j.2

def distance (x : R.native.K) :=
  ∑ j, D.discrepancy x j * conj (D.discrepancy x j)

theorem distance_one : D.distance 1 = 0 := by
  simp [distance,discrepancy]

theorem base_of_zero {x : R.native.K} (hx : D.distance x = 0) :
    D.coords x = D.coords 1 := by
  have ht := congrArg Complex.re hx
  simp only [distance,Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,Complex.zero_re] at ht
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ Complex.normSq_nonneg (D.discrepancy x j))).mp ht
  exact Matrix.ext fun i j ↦ sub_eq_zero.mp
    (Complex.normSq_eq_zero.mp (h (i,j) (Finset.mem_univ _)))

theorem real (x : R.native.K) : conj (D.distance x) = D.distance x := by
  simp only [distance,map_sum,map_mul,starRingEnd_self_apply]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

variable (H : D.Data)
include H

theorem in_regular : D.distance ∈ D.regular H := by
  have hd (j : Slot (Fin n)) : (fun x ↦ D.discrepancy x j) ∈ D.regular H :=
    D.polynomial_regular H (D.algebra.sub_mem
      (D.entries_polynomial j.1 j.2) (D.constant _))
  have he (j : Slot (Fin n)) : (fun x ↦ conj (D.discrepancy x j)) ∈ D.regular H := by
    simp only [discrepancy,map_sub]
    exact (D.regular H).sub_mem (D.conjugate_entry H _ _) ((D.regular H).algebraMap_mem _)
  have ht (j : Slot (Fin n)) :
      (fun x ↦ D.discrepancy x j * conj (D.discrepancy x j)) ∈ D.regular H :=
    (D.regular H).mul_mem (hd j) (he j)
  unfold distance
  simpa only [Finset.sum_fn] using
    (D.regular H).sum_mem (t := Finset.univ) (fun j _ ↦ ht j)

end Picture

end BMSZ.Theory.SiegelSymSpectrum
