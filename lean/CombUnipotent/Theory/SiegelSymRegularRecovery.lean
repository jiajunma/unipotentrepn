import CombUnipotent.Theory.SiegelSymRegularDistance

/-! # Recovering untwisted right-finite sections by the compact algebra -/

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

attribute [local instance] dk_left

def Stabilizer : Prop := ∀ y, D.coords y = D.coords 1 → y.val ∈ u.frame.native.large

theorem fixed (h : D.Stabilizer) (v : L.X) (y : R.native.K)
    (hy : D.distance y = 0) (x : R.native.K) :
    D.untwist v (y⁻¹*x) = D.untwist v x := by
  let t : u.frame.native.large.comap R.native.K.subtype :=
    ⟨y⁻¹,u.frame.native.large.inv_mem (h y (D.base_of_zero hy))⟩
  have hv (v : L.X) := ((B.full (B.compact v)).mp (Set.mem_range_self v)).2 t x
  apply mul_left_cancel₀ (monoid_ne D.twist (y⁻¹*x))
  rw [restore,hv v,D.twist_at (y⁻¹*x),hv (D.embed false 0 1),← D.twist_at,
    mul_assoc,restore]

variable (H : D.Data)
include H

theorem right_finite (h : D.Stabilizer) (v : L.X) (hv : FiniteFunction (B.compact v)) :
    D.untwist v ∈ D.regular H := by
  have hz := D.in_regular H
  let z : C(R.native.K,ℂ) := ⟨_,(D.regular_finite H hz).cont⟩
  have hs : (fun x ↦ conj (z x)) ∈ D.regular H := by
    change (fun x ↦ conj (D.distance x)) ∈ _
    simp only [D.real]
    exact hz
  exact Tube.FiniteFunction.recover R.dk (D.regular H)
    (fun _ hp ↦ D.regular_finite H hp)
    (fun _ hp ↦ D.regular_translate H hp) z hz hs D.distance_one
    (D.finite_untwist hv) (D.fixed h v)

theorem realize (h : D.Stabilizer) (v : L.X) (hv : FiniteFunction (B.compact v)) :
    ∃ a p, SiegelSymmetric.Symmetric p ∧ D.embed false a p = v := by
  obtain ⟨a,p,hp,he⟩ := D.regular_section H (D.right_finite H h v hv)
  refine ⟨a,p,hp,B.inj (ContinuousMap.ext fun x ↦ ?_)⟩
  rw [← D.restore,he,D.restore]

end Picture

end BMSZ.Theory.SiegelSymSpectrum
