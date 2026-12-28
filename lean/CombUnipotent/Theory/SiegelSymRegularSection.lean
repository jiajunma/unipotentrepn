import CombUnipotent.Theory.SiegelSymRegularLaurent

/-! # Dividing out the common compact character -/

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

def untwist (v : L.X) (x : R.native.K) := (D.twist x)⁻¹ * B.compact v x

theorem restore (v : L.X) (x : R.native.K) : D.twist x * D.untwist v x = B.compact v x :=
  mul_inv_cancel_left₀ (monoid_ne _ _) _

theorem twist_at (x : R.native.K) : D.twist x = B.compact (D.embed false 0 1) x := by
  rw [D.evaluate,neg_zero,zpow_zero,map_one,mul_one,mul_one]

variable (H : D.Data)
include H

theorem untwist_embed (a : ℤ) (p : Polynomials n) :
    D.untwist (D.embed false a p) ∈ D.regular H := by
  have he : D.untwist (D.embed false a p) =
      (fun x ↦ D.δ x ^ (-a)) * (fun x ↦ eval (D.point false x) p) := by
    funext x
    rw [untwist,D.evaluate,mul_assoc,inv_mul_cancel_left₀ (monoid_ne _ _)]
    rfl
  rw [he]
  exact (D.regular H).mul_mem (D.power_regular H _) (Tube.Laurent.substitute _
    (z := D.point false) (fun j ↦ D.polynomial_regular H (D.entries_polynomial _ _)) p)

theorem regular_section {f : R.native.K → ℂ} (hf : f ∈ D.regular H) :
    ∃ a p, SiegelSymmetric.Symmetric p ∧ D.untwist (D.embed false a p) = f := by
  obtain ⟨d,p,hp,h⟩ := hf
  refine ⟨d,p,hp,?_⟩
  funext x
  specialize h x
  change eval (D.point false x) p = D.δ x ^ d * f x at h
  rw [untwist,D.evaluate,mul_assoc,inv_mul_cancel_left₀ (monoid_ne _ _)]
  change D.δ x ^ (-(d:ℤ)) * eval (D.point false x) p = f x
  rw [h,zpow_neg,zpow_natCast,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (monoid_ne _ _)),one_mul]

end Picture

end BMSZ.Theory.SiegelSymSpectrum
